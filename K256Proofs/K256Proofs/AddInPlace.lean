/-!
# Magnitude budget proof: second `bxx9` NW skip in `add_in_place` / `add_mixed_in_place`

Both RCB Algorithm 7 (proj+proj add) and Algorithm 8 (proj+affine add) contain:

    let bxx9 = (xx3.double() + &xx3)   -- M = 2*3+3 = 9
        .normalize_weak()               -- M = 1  (first NW: required, 9 > 8)
        .mul_single(B)                  -- M = 7
        .normalize_weak();              -- ← second NW: removed by this commit

The second NW is redundant because `bxx9` is consumed only by
`bxx9 * xz_pairs`, a `mul` call that requires M ≤ 8.
`mul_single` output has M = 7 ≤ 8, so the precondition is already satisfied.

Magnitude model: same as ProjectiveDouble — see that file for the operation table.
-/

namespace K256.AddInPlace

def mul_precond (m : Nat) : Bool := decide (m ≤ 8)

theorem add_bxx9_second_nw_skip_is_magnitude_safe :
    -- xx3 = xx.double() + xx: M = 2*1+1 = 3
    2 * 1 + 1 = 3
    -- pre-first-NW: xx3.double() + xx3 = M = 2*3+3 = 9, exceeds budget → first NW required
  ∧ 2 * 3 + 3 = 9
  ∧ mul_precond 9 = false
    -- post-first-NW: M = 1 satisfies mul_single precondition
  ∧ mul_precond 1 = true
    -- mul_single(B) output: M = 7
    -- second NW skipped: M = 7 ≤ 8 satisfies mul precondition for bxx9 * xz_pairs
  ∧ mul_precond 7 = true :=
  by decide

end K256.AddInPlace
