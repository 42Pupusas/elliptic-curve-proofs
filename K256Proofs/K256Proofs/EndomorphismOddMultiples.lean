/-!
# β-derived odd multiples: correctness

Proof obligation for the optimization in `WnafSlot::pair_from`:
the odd multiples of β(P) equal β applied entry-wise to the odd
multiples of P. This lets `pair_from` build only one odd-multiples
table and derive the second by per-entry endomorphism (one field
mul / entry vs a full RCB add / entry).

## Statement

Let `(G, +, 0)` be an abelian group (the secp256k1 elliptic-curve
group) and `β : G → G` a group homomorphism (the secp256k1 GLV
endomorphism, β(P) = (β·X, Y, Z) in homogeneous projective coords;
`Beta = ENDOMORPHISM_BETA` is an order-3 element of F_p such that
β acts as multiplication by λ in the scalar group).

For any P ∈ G and any odd k ∈ ℕ,

    k · β(P) = β(k · P).

In particular, the table

    table_p[i]    = (2i+1) · P
    table_beta[i] = (2i+1) · β(P)

satisfies `table_beta[i] = β(table_p[i])` for every i.

## Trust base

We trust that `ProjectivePoint::endomorphism` in the Rust source
implements a group homomorphism. This is justified because secp256k1
has a well-known GLV endomorphism: with β = ENDOMORPHISM_BETA and
λ = (the scalar such that β(P) = λ·P), every curve point (x, y)
maps to (β·x, y), and (β·x, y) is on the curve iff (x, y) is
(verified by substituting into y² = x³ + 7 modulo p — β³ = 1 mod p).

## What this file proves

A fully abstract statement: in any abelian group with any
endomorphism, the odd multiples of `φ(P)` equal `φ` applied to the
odd multiples of `P`. The proof is by induction on the index using
the homomorphism property `φ(P + Q) = φ(P) + φ(Q)`.

-/

namespace K256.EndomorphismOddMultiples

universe u

/-- An additive abelian group, abstracted from elliptic-curve
    points. We need only the operations and laws used by the
    `build_odd_multiples` recurrence: addition, doubling, and
    associativity / commutativity. -/
structure AbGroup where
  α : Type u
  zero : α
  add : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a

/-- A group homomorphism: respects addition AND the identity. We list
    `φ(0) = 0` as an explicit axiom rather than derive it: in a Lean
    `AbGroup` we don't have inverses, so the standard derivation
    `φ(0) = φ(0+0) = φ(0)+φ(0) ⇒ φ(0) = 0` requires cancellation we
    haven't axiomatized. The secp256k1 endomorphism trivially satisfies
    `β((0,1,0)) = (β·0, 1, 0) = (0,1,0)` (the projective identity has
    x=0; multiplying x by β gives 0, the other coords are unchanged),
    so the discharge in the Rust setting is direct. -/
structure Hom (G : AbGroup) where
  φ : G.α → G.α
  φ_add : ∀ a b, φ (G.add a b) = G.add (φ a) (φ b)
  φ_zero : φ G.zero = G.zero

/-- Scalar multiplication by a non-negative integer: `n · P = P + P + ... + P` (n times). -/
def nsmul (G : AbGroup) (n : Nat) (P : G.α) : G.α :=
  match n with
  | 0 => G.zero
  | n+1 => G.add P (nsmul G n P)

/-- **Group homomorphisms commute with scalar multiplication.**

    Proof by induction on `n`:
    * Base: `φ(0·P) = φ(0) = 0 = 0·φ(P)` by `φ_zero`.
    * Step: `φ((n+1)·P) = φ(P + n·P) = φ(P) + φ(n·P) = φ(P) + n·φ(P) = (n+1)·φ(P)`
      using `φ_add` and the IH. -/
theorem nsmul_hom (G : AbGroup) (h : Hom G) (n : Nat) (P : G.α) :
    h.φ (nsmul G n P) = nsmul G n (h.φ P) := by
  induction n with
  | zero =>
    show h.φ G.zero = G.zero
    exact h.φ_zero
  | succ n ih =>
    show h.φ (G.add P (nsmul G n P)) = G.add (h.φ P) (nsmul G n (h.φ P))
    rw [h.φ_add, ih]

/-- The odd multiples of `P`: index `i` gives `(2i+1)·P`. The
    `build_odd_multiples` Rust function constructs `[P, 3P, 5P, …, 15P]`
    for `WNAF_TABLE_SIZE = 8`; this corresponds to `i = 0, 1, …, 7`. -/
def odd_multiples (G : AbGroup) (P : G.α) : Nat → G.α :=
  fun i => nsmul G (2 * i + 1) P

/-- **Main theorem.** The `i`-th odd multiple of `φ(P)` equals `φ` applied
    to the `i`-th odd multiple of `P`:

      odd_multiples (φ P) i = φ (odd_multiples P i)

    Concretely: `(2i+1) · β(P) = β((2i+1) · P)`.

    This justifies the optimization in `WnafSlot::pair_from`:

      table_p[i]    = build_odd_multiples(p)[i]
      table_beta[i] = endomorphism(table_p[i])    -- new path
                    = build_odd_multiples(endomorphism(p))[i]    -- old path

    Both paths produce identical tables; the new path saves ~7 RCB adds +
    1 double per call by avoiding the second `build_odd_multiples`. -/
theorem odd_multiples_hom (G : AbGroup) (h : Hom G) (P : G.α) (i : Nat) :
    odd_multiples G (h.φ P) i = h.φ (odd_multiples G P i) := by
  unfold odd_multiples
  rw [nsmul_hom]

/-! ### Sanity check: the recurrence from `build_odd_multiples`

The Rust source builds odd multiples by adding `2P` repeatedly:

    out[0] = P
    out[i] = out[i-1] + 2P    for i ≥ 1

We verify the closed form `out[i] = (2i+1)·P` matches. -/

/-- The recurrence used by `build_odd_multiples`. -/
def odd_multiples_rec (G : AbGroup) (P : G.α) : Nat → G.α
  | 0 => P
  | i+1 => G.add (odd_multiples_rec G P i) (G.add P P)

/-- `add` is left-associative on a doubled element. (Helper for the
    closed-form proof.) -/
private theorem add_double_step (G : AbGroup) (a P : G.α) :
    G.add a (G.add P P) = G.add (G.add a P) P := by
  rw [← G.add_assoc]

/-- The recurrence matches the closed form `(2i+1) · P`. -/
theorem odd_multiples_rec_eq_nsmul (G : AbGroup) (P : G.α) (i : Nat) :
    odd_multiples_rec G P i = nsmul G (2 * i + 1) P := by
  induction i with
  | zero =>
    show P = G.add P G.zero
    rw [G.add_comm, G.zero_add]
  | succ n ih =>
    show G.add (odd_multiples_rec G P n) (G.add P P) = nsmul G (2 * (n+1) + 1) P
    rw [ih, add_double_step]
    -- Goal: G.add (G.add (nsmul (2n+1) P) P) P = nsmul (2(n+1)+1) P
    -- Unfold nsmul on RHS: 2(n+1)+1 = 2n+3 = (2n+1)+2, so
    --   nsmul (2n+3) P = P + nsmul (2n+2) P = P + (P + nsmul (2n+1) P)
    -- Let X = nsmul (2n+1) P. We need: (X + P) + P = P + (P + X).
    show G.add (G.add (nsmul G (2 * n + 1) P) P) P =
         G.add P (G.add P (nsmul G (2 * n + 1) P))
    -- (X + P) + P = X + (P + P) = (P + P) + X = P + (P + X)
    rw [G.add_assoc, G.add_comm (nsmul G (2 * n + 1) P) (G.add P P), G.add_assoc]

end K256.EndomorphismOddMultiples
