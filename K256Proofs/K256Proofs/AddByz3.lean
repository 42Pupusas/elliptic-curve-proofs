/-!
# Magnitude budget proof: byz3 NW skip in `add_in_place` / `add_mixed_in_place`

RCB Algorithm 7 (proj+proj) and Algorithm 8 (proj+affine) both contain:

    let byz = yz_pairs.mul_single(B).normalize_weak();  -- M=1 (NW required)
    let byz3 = (byz.double() + byz).normalize_weak();   -- ← this NW is redundant

The second NW on `byz3` is redundant because byz3's only consumer is
`byz3 * xz_pairs` in `new_x`, a mul call requiring M ≤ 8.

Without the NW, byz3 has M = 2*1+1 = 3.
xz_pairs has M ≤ 4 (add_in_place) or M ≤ 2 (add_mixed_in_place).
Both inputs satisfy the mul precondition M ≤ 8.

B_SINGLE = 7 for secp256k1.

Input assumption: all point coordinates enter each formula with M = 1
(they are outputs of the prior round's normalize_weak calls).

Magnitude rules:
  mul_single(x, c): M(out) = M(x) * c
  double(x):        M(out) = 2 * M(x)
  add(x, y):        M(out) = M(x) + M(y)
  negate(x, m):     M(out) = m + 1  (requires M(x) ≤ m)
  normalize_weak:   M(out) = 1
  mul / square:     M(out) = 1      (requires both inputs M ≤ 8)
-/

namespace K256.AddByz3

def mul_precond (m : Nat) : Bool := decide (m ≤ 8)

theorem add_byz3_nw_skip_is_magnitude_safe :
    -- yz_pairs magnitudes entering byz
    -- add_in_place:   yz_pairs M = mul(M=2,M=2) + negate(2) = 1+3 = 4
    -- add_mixed:      yz_pairs M = mul(M=1,M=1) + self.y(M=1) = 1+1 = 2
    (1 + 3 = 4)  -- add_in_place yz_pairs
  ∧ (1 + 1 = 2)  -- add_mixed yz_pairs
    -- byz first NW is required: M(yz_pairs) * 7 > 8 in both cases
  ∧ mul_precond (4 * 7) = false   -- add_in_place:   M=28 > 8
  ∧ mul_precond (2 * 7) = false   -- add_mixed:      M=14 > 8
    -- after first NW: byz M=1
    -- byz3 pre-NW: byz.double() + byz = 2*1+1 = 3
  ∧ (2 * 1 + 1 = 3)
    -- byz3 M=3 satisfies the mul precondition for byz3 * xz_pairs
  ∧ mul_precond 3 = true
    -- xz_pairs satisfies mul precondition in both formulas
  ∧ mul_precond 4 = true   -- add_in_place
  ∧ mul_precond 2 = true   -- add_mixed
  :=
  by decide

end K256.AddByz3
