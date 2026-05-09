/-!
# Variable-time Montgomery batch inversion — correctness

Proof obligation for the per-`VerifyingKey` affine-table cache:
the hand-rolled vartime `batch_invert` returns either `none` (some
input was zero) or a sequence `ws` such that `∀ i, z i · ws i = 1`.

## Algorithm (Montgomery's trick)

Given non-zero inputs `z₀, ..., z_{n−1}`:

  * Forward:  `p₀ = z₀`,  `p_i = p_{i−1} · z_i`.
  * Invert:   `u_{n−1} = p_{n−1}⁻¹`.
  * Backward: `w_{n−1} = u_{n−1} · p_{n−2}`,
              `u_{i−1} = u_i · z_i`,
              `w_{i−1} = u_{i−1} · p_{i−2}` (and `w₀ = u₀`).

The standard correctness argument is the closed form

    w_i  =  u_top · ∏_{j ≠ i, j < n} z_j

and then `z_i · w_i = u_top · ∏_{j < n} z_j = one`. We formalize that
here, abstracted over a generic field-like structure to stay
independent of the actual `FieldElement5x52` carry behavior.

## Trust base

We trust that `mul`, `square`, and `invert_vartime` correctly implement
the field operations modulo p, and that the Rust translation iterates
over the same indices in the same order as the Lean spec.
-/

namespace K256.BatchInvertVartime

/-- Abstract commutative field with a partial inverse. -/
structure CommField where
  α        : Type
  zero     : α
  one      : α
  mul      : α → α → α
  /-- Partial inverse. `inv_opt z = some w → mul z w = one`. -/
  inv_opt  : α → Option α
  /-- Multiplicative associativity. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Multiplicative commutativity. -/
  mul_comm : ∀ a b, mul a b = mul b a
  /-- One is a left identity. -/
  one_mul  : ∀ a, mul one a = a
  /-- Inverse spec: when `inv_opt z = some w`, multiplication recovers `one`. -/
  mul_inv_of_some : ∀ z w, inv_opt z = some w → mul z w = one
  /-- Zero has no inverse. -/
  inv_zero : inv_opt zero = none
  /-- Non-zero values have an inverse. -/
  inv_ne_zero : ∀ z, z ≠ zero → ∃ w, inv_opt z = some w
  /-- The field is non-trivial: `one ≠ zero`. (Standard field axiom.) -/
  one_ne_zero : one ≠ zero

namespace CommField

variable (F : CommField)

/-- One is a right identity (corollary of `one_mul` + `mul_comm`). -/
theorem mul_one (a : F.α) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

/-! ### Prefix products and the "skip i" product -/

/-- `prefix_product_lt z n = z 0 · z 1 · ... · z (n-1)`,
    with `prefix_product_lt z 0 = one`.

    (The `_lt` suffix distinguishes from a `..n` inclusive variant.) -/
def prefix_product_lt (z : Nat → F.α) : Nat → F.α
  | 0 => F.one
  | n+1 => F.mul (prefix_product_lt z n) (z n)

/-- `product_excluding z n i = z 0 · z 1 · ... · z (n-1)` with the
    factor `z i` omitted (if `i ≥ n`, no factor is omitted). -/
def product_excluding (z : Nat → F.α) (i : Nat) : Nat → F.α
  | 0 => F.one
  | n+1 =>
      if n = i then product_excluding z i n
      else F.mul (product_excluding z i n) (z n)

/-! ### Algebraic facts -/

/-- For `n ≤ i`, the skip never triggers, so `product_excluding` agrees
    with `prefix_product_lt`. -/
theorem excluding_eq_prefix_below
    (z : Nat → F.α) (i n : Nat) (h : n ≤ i) :
    F.product_excluding z i n = F.prefix_product_lt z n := by
  induction n with
  | zero =>
      -- both sides are `one`
      rfl
  | succ n ih =>
      -- product_excluding z i (n+1): the if-branch checks n = i.
      -- We have n + 1 ≤ i, so n < i, so n ≠ i.
      have hn_lt_i : n < i := by omega
      have hn_ne_i : n ≠ i := Nat.ne_of_lt hn_lt_i
      show (if n = i then F.product_excluding z i n
            else F.mul (F.product_excluding z i n) (z n)) =
           F.mul (F.prefix_product_lt z n) (z n)
      have step : (if n = i then F.product_excluding z i n
                   else F.mul (F.product_excluding z i n) (z n)) =
                  F.mul (F.product_excluding z i n) (z n) := by
        simp [hn_ne_i]
      rw [step, ih (by omega)]

/-- The full prefix product factors through `product_excluding`. -/
theorem prefix_product_lt_eq_excl_mul
    (z : Nat → F.α) (n i : Nat) (h : i < n) :
    F.prefix_product_lt z n =
      F.mul (F.product_excluding z i n) (z i) := by
  induction n with
  | zero =>
      -- contradiction with i < 0
      omega
  | succ n ih =>
      -- Case-split on whether i = n or i < n.
      by_cases hin : i = n
      · -- i = n: prefix_product_lt z (n+1) = mul (prefix z n) (z n).
        --   product_excluding z i (n+1) with n = i has the dropped-factor branch:
        --   product_excluding z i (n+1) = product_excluding z i n.
        subst hin
        -- Unfold both sides explicitly.
        have lhs_eq : F.prefix_product_lt z (i+1) =
            F.mul (F.prefix_product_lt z i) (z i) := rfl
        have rhs_step : F.product_excluding z i (i+1) =
            F.product_excluding z i i := by
          show (if i = i then F.product_excluding z i i
                else F.mul (F.product_excluding z i i) (z i)) =
               F.product_excluding z i i
          simp
        rw [lhs_eq, rhs_step]
        -- Goal now: mul (prefix_product_lt z i) (z i) =
        --           mul (product_excluding z i i) (z i)
        -- Reduces to: prefix_product_lt z i = product_excluding z i i.
        congr 1
        -- Sublemma: prefix_product_lt and product_excluding agree on lengths
        -- ≤ skip-index, because the skip never triggers.
        exact (excluding_eq_prefix_below F z i i (Nat.le_refl i)).symm
      · -- i < n: prefix_product_lt z (n+1) = mul (prefix z n) (z n);
        --   product_excluding z i (n+1) at length n+1 with skip-index i ≠ n
        --   is mul (product_excluding z i n) (z n).
        have hi_lt_n : i < n := by omega
        show F.mul (F.prefix_product_lt z n) (z n) =
             F.mul (if n = i then F.product_excluding z i n
                    else F.mul (F.product_excluding z i n) (z n)) (z i)
        have neq : n ≠ i := fun h => hin h.symm
        -- Reduce the if (n = i is false)
        have step : (if n = i then F.product_excluding z i n
                     else F.mul (F.product_excluding z i n) (z n)) =
                    F.mul (F.product_excluding z i n) (z n) := by
          simp [neq]
        rw [step]
        -- Goal: prefix z n · z n = (product_excluding z i n · z n) · z i
        -- Use IH: prefix z n = product_excluding z i n · z i.
        rw [ih hi_lt_n]
        -- Now: (product_excluding z i n · z i) · z n = (product_excluding z i n · z n) · z i
        -- This is just associativity + commutativity on the rightmost two factors.
        rw [F.mul_assoc, F.mul_assoc]
        rw [F.mul_comm (z i) (z n)]

/-! ### The batch-invert correctness statement

If `u_top` is an inverse of `prefix_product_lt z n` (the product of all
n inputs), then defining `ws i := u_top · product_excluding z i n`
gives a batch inverse on `[0, n)`.
-/

/-- Closed-form correctness: with `u_top` an inverse of the full
    product, every `ws i = u_top · ∏_{j ≠ i, j < n} z j` is a
    multiplicative inverse of `z i`. -/
theorem mul_z_ws_eq_one
    (z : Nat → F.α) (n : Nat) (u_top : F.α)
    (h_inv : F.mul (F.prefix_product_lt z n) u_top = F.one)
    (i : Nat) (hi : i < n) :
    F.mul (z i) (F.mul u_top (F.product_excluding z i n)) = F.one := by
  -- Goal: z i · (u_top · product_excluding z i n) = one.
  -- Step 1: rewrite z i · (...) using comm/assoc to get
  --   u_top · (product_excluding z i n · z i)
  rw [show F.mul (z i) (F.mul u_top (F.product_excluding z i n)) =
        F.mul u_top (F.mul (F.product_excluding z i n) (z i)) from ?step1]
  · -- Step 2: replace product_excluding · z i with prefix_product_lt z n
    rw [← F.prefix_product_lt_eq_excl_mul z n i hi]
    -- Goal: u_top · prefix_product_lt z n = one. Use commutativity on h_inv.
    rw [F.mul_comm]
    exact h_inv
  · -- Discharge step1: rearrange via assoc + comm.
    rw [← F.mul_assoc]
    rw [F.mul_comm (z i) u_top]
    rw [F.mul_assoc]
    rw [F.mul_comm (F.product_excluding z i n) (z i)]

/-! ### Top-level interface

`IsBatchInverse z ws n` is the contract the algorithm satisfies.
-/

/-- `IsBatchInverse z ws n`: ws is a length-n batch inverse of z. -/
def IsBatchInverse (z ws : Nat → F.α) (n : Nat) : Prop :=
  ∀ i : Fin n, F.mul (z i.val) (ws i.val) = F.one

/-- Final: the algorithm's output, defined as
    `ws i := u_top · product_excluding z i n` (which is what the Rust
    unwind computes), is a batch inverse whenever `u_top` is an
    inverse of the full product. -/
theorem batch_invert_correct
    (z : Nat → F.α) (n : Nat) (u_top : F.α)
    (h_inv : F.mul (F.prefix_product_lt z n) u_top = F.one) :
    F.IsBatchInverse z (fun i => F.mul u_top (F.product_excluding z i n)) n := by
  intro i
  exact F.mul_z_ws_eq_one z n u_top h_inv i.val i.isLt

/-! ### Non-zero inputs imply the algorithm succeeds

If every `z i` is non-zero (i ∈ [0, n)) and the field is an integral
domain, then `prefix_product_lt z n` is non-zero, so `inv_opt` returns
`some u_top` and the algorithm produces a batch inverse.
-/

/-- The integral-domain property — separated from `CommField` because
    the abstract structure should remain general. The `FieldElement`
    instance has it because `F_p` for prime p is a domain. -/
class IntegralDomain (F : CommField) : Prop where
  no_zero_divisors : ∀ a b : F.α, F.mul a b = F.zero → a = F.zero ∨ b = F.zero

/-- All inputs non-zero on `[0, n)`. -/
def is_nonzero (z : Nat → F.α) (n : Nat) : Prop :=
  ∀ i : Fin n, z i.val ≠ F.zero

variable [IntegralDomain F]

/-- `prefix_product_lt z n` is non-zero in an integral domain when all
    inputs in `[0, n)` are non-zero. -/
theorem prefix_product_lt_ne_zero
    (z : Nat → F.α) (n : Nat) (h : F.is_nonzero z n) :
    F.prefix_product_lt z n ≠ F.zero := by
  induction n with
  | zero =>
      -- prefix_product_lt z 0 = one ≠ zero  (axiom of CommField)
      show F.one ≠ F.zero
      exact F.one_ne_zero
  | succ n ih =>
      show F.mul (F.prefix_product_lt z n) (z n) ≠ F.zero
      intro hmul
      rcases IntegralDomain.no_zero_divisors _ _ hmul with hp | hz
      · apply ih
        · intro i; exact h ⟨i.val, by omega⟩
        · exact hp
      · exact h ⟨n, by omega⟩ hz

end CommField

end K256.BatchInvertVartime
