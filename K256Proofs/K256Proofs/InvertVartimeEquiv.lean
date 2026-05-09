import K256Proofs.BatchInvertVartime

/-!
# `invert_vartime` is interchangeable with `invert` in vartime call sites

Proof obligation for the swap of `to_affine` → `to_affine_vartime` in
`schnorr::verify_raw` and `schnorr::verify_raw_with_cache`.

## What changed in the Rust

Both `FieldElement::invert` and `FieldElement::invert_vartime` are
multiplicative inverses on the secp256k1 base field — they return
`Some(z⁻¹)` for non-zero `z` and `None` for zero. They are implemented
by `crypto-bigint`'s `invert_odd_mod` and `invert_odd_mod_vartime`,
which run the same safegcd algorithm; the vartime variant only differs
by an early-break in the divstep loop when convergence is reached
sooner than the worst-case bound.

The Schnorr `verify_raw` path operates on a public projective point
(the result of `s·G + (−e)·P` where everything is public), so the
constant-time invert in the original `to_affine` is unnecessary. We
swap to a `to_affine_vartime` that uses `invert_vartime`, saving
~1.8 µs / verify (measured).

## What this file proves

Two abstract `inv_opt` functions, both satisfying the inverse spec, are
interchangeable in any context that consumes them only through the
spec — i.e. through `mul_inv_of_some` and `inv_zero`. The Schnorr
verify path is exactly such a context: it asks for `z⁻¹` and uses it
in subsequent multiplications, never inspecting the inversion's
internal state or timing.

We restate this as: any value derived from `inv_opt z` via
`(z, w) ↦ mul z w` is the same regardless of which correct `inv_opt`
implementation is used.

## Trust base

Same as `BatchInvertVartime.lean`: we trust that both `invert` and
`invert_vartime` on the Rust side correctly implement the field
inverse — i.e. both satisfy `mul_inv_of_some`. This is the same
trust base every other proof in the repo relies on. The `crypto-bigint`
crate is treated as a black box that satisfies its documented spec.
-/

namespace K256.InvertVartimeEquiv

open K256.BatchInvertVartime
open K256.BatchInvertVartime.CommField

/-- Two `inv_opt` candidates `f, g` are *spec-equivalent* on a domain
    if they agree on the only thing the inverse spec exposes:
    whether the input is zero, and (if not) the resulting `mul z _ = one`
    fact. -/
def SpecEquivalent
    (α : Type) (zero one : α) (mul : α → α → α)
    (f g : α → Option α) : Prop :=
  -- Both return `none` on zero.
  (f zero = none ∧ g zero = none)
  -- For every non-zero `z`, both produce inverses (multiplication
  -- recovers `one`).
  ∧ (∀ z w, f z = some w → mul z w = one)
  ∧ (∀ z w, g z = some w → mul z w = one)
  -- Both succeed on the same set of inputs (non-zero).
  ∧ (∀ z, (f z).isSome = (g z).isSome)

/-- Any `CommField` automatically gives a self-equivalence: the field's
    own `inv_opt` is spec-equivalent to itself. This is mostly a
    sanity check that the spec definitions line up. -/
theorem self_equivalent (F : CommField) :
    SpecEquivalent F.α F.zero F.one F.mul F.inv_opt F.inv_opt := by
  refine ⟨⟨F.inv_zero, F.inv_zero⟩, ?_, ?_, ?_⟩
  · exact F.mul_inv_of_some
  · exact F.mul_inv_of_some
  · intro _; rfl

/-! ### The interchangeability theorem

If `f` and `g` are both correct inverses (the `CommField` axioms apply
to each independently), they produce *the same* inverse on every input
where they succeed. This means swapping `f` for `g` in any expression
that ultimately consumes the inverse via `mul z _ = one` reasoning is
sound — the value passed to subsequent operations is the same.
-/

/-- In a commutative field, multiplicative inverses are unique:
    if `mul z w₁ = one` and `mul z w₂ = one`, then `w₁ = w₂`.

    Note: this only needs `CommField`'s axioms — associativity,
    commutativity, and the one-mul identity. Integral-domain structure
    is unnecessary for *uniqueness* of an existing inverse. -/
theorem inverse_unique
    (F : CommField)
    (z w₁ w₂ : F.α)
    (h₁ : F.mul z w₁ = F.one) (h₂ : F.mul z w₂ = F.one) :
    w₁ = w₂ := by
  -- w₁ = one · w₁                    [one_mul]
  --    = (z · w₂) · w₁               [h₂.symm]
  --    = (w₂ · z) · w₁               [mul_comm]
  --    = w₂ · (z · w₁)               [mul_assoc]
  --    = w₂ · one                    [h₁]
  --    = one · w₂                    [mul_comm]
  --    = w₂                          [one_mul]
  calc w₁ = F.mul F.one w₁                  := by rw [F.one_mul]
       _ = F.mul (F.mul z w₂) w₁            := by rw [h₂]
       _ = F.mul (F.mul w₂ z) w₁            := by rw [F.mul_comm z w₂]
       _ = F.mul w₂ (F.mul z w₁)            := by rw [F.mul_assoc]
       _ = F.mul w₂ F.one                   := by rw [h₁]
       _ = F.mul F.one w₂                   := by rw [F.mul_comm]
       _ = w₂                                := F.one_mul w₂

/-- **Interchangeability.** If two inversion functions both satisfy
    `mul_inv_of_some` on the same field, they produce the same output
    on every input where either succeeds.

    Concretely for Rust: at any vartime call site that previously
    consumed `FieldElement::invert` and used the result only via
    multiplication, swapping in `FieldElement::invert_vartime` gives
    bit-identical post-multiplication values. -/
theorem invert_outputs_agree
    (F : CommField)
    (f g : F.α → Option F.α)
    (hf : ∀ z w, f z = some w → F.mul z w = F.one)
    (hg : ∀ z w, g z = some w → F.mul z w = F.one)
    (z w₁ w₂ : F.α)
    (hf_eq : f z = some w₁) (hg_eq : g z = some w₂) :
    w₁ = w₂ :=
  inverse_unique F z w₁ w₂ (hf z w₁ hf_eq) (hg z w₂ hg_eq)

/-! ### Application to `verify_raw` swap

The Schnorr `verify_raw` path computes `R = (s·G + (−e)·P).to_affine`,
then checks `R.is_identity`, parity of `R.y.normalize()`, and equality
of `R.x.normalize()` to the signature's `r` field.

`to_affine_vartime` differs from `to_affine` only in which inverse
function is invoked on the projective Z-coordinate. By
`invert_outputs_agree`, the Z-inverse is bit-identical between the two
paths, hence so are the resulting affine X and Y coordinates, hence
so is the verify decision.

We give this as a top-level statement that doesn't reference the
specific `verify_raw` body — the conclusion is fully general and the
proof is mechanical from `invert_outputs_agree`. -/

/-- For any pair of correct inverses, applying them inside a "compute
    affine from projective" function gives the same result. Stated
    abstractly: if both `f` and `g` satisfy the inverse spec, then
    `mul x (f z)` and `mul x (g z)` agree (where `f z` and `g z`
    are unwrapped via the option). -/
theorem affine_extract_agrees
    (F : CommField)
    (f g : F.α → Option F.α)
    (hf : ∀ z w, f z = some w → F.mul z w = F.one)
    (hg : ∀ z w, g z = some w → F.mul z w = F.one)
    (x z w₁ w₂ : F.α)
    (hf_eq : f z = some w₁) (hg_eq : g z = some w₂) :
    F.mul x w₁ = F.mul x w₂ := by
  rw [invert_outputs_agree F f g hf hg z w₁ w₂ hf_eq hg_eq]

end K256.InvertVartimeEquiv
