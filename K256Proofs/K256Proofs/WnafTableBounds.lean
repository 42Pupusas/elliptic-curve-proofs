/-!
# wNAF table index bounds

Proof obligation for the `wnaf_table` size reduction in `group::wnaf`:
allocating `2^(w-2)` entries suffices, rather than the previous `2^(w-1)`.

## Background

The `wnaf_table` function builds a lookup table of odd multiples of a
base point. During scalar multiplication, `wnaf_exp` / `wnaf_multi_exp`
look up table entries by index `|d| / 2`, where `d` is a non-zero wNAF
digit.

The wNAF representation with window size `w` produces digits that are:
  * either zero, or
  * odd integers with `|d| ≤ 2^(w-1) - 1`.

The table index for digit `d` is `|d| / 2` (integer division). The
maximum index is therefore `(2^(w-1) - 1) / 2 = 2^(w-2) - 1` (since
`2^(w-1) - 1` is odd, the division rounds down).

This means only indices `0` through `2^(w-2) - 1` are ever accessed,
requiring exactly `2^(w-2)` table entries. The previous code allocated
`2^(w-1)` entries — twice as many as needed.

## What this file proves

1. `wnaf_table_index_bound`: the table index `|d| / 2` is strictly less
   than `2^(w-2)` for any valid non-zero wNAF digit with window `w ≥ 2`.

2. `k256_wnaf_table_index_bound`: concrete instantiation for `w = 5`
   (the window size used by the k256 crate), showing `|d| / 2 < 8`.

## Trust base

We model the wNAF digit validity predicate directly from the algorithm
in `group::wnaf::wnaf_form`: a non-zero digit is emitted as
`window_val` when `window_val < width/2` (positive) or
`window_val - width` when `window_val ≥ width/2` (negative), where
`width = 2^w`. The magnitude bound `|d| ≤ 2^(w-1) - 1` follows from
`window_val ∈ [1, 2^w - 1]` and the encoding.

## References

  * `group::wnaf::wnaf_form` — the wNAF encoding algorithm
  * `group::wnaf::wnaf_exp`, `wnaf_multi_exp` — table lookup by `|d| / 2`
  * `group::wnaf::wnaf_table` — the table construction function
-/

namespace K256.WnafTableBounds

/-! ### Validity predicate for wNAF digits

We phrase the predicate over `Nat` (the absolute value) rather than
`Int`, since the table index only depends on `|d|`. This avoids
bridging `Int.mod` to `Nat.mod`. -/

/-- A natural number `n` is a valid wNAF digit magnitude for window
    size `w` if it is odd, non-zero, and at most `2^(w-1) - 1`. -/
def ValidWnafMagnitude (n : Nat) (w : Nat) : Prop :=
  n ≥ 1 ∧ n % 2 = 1 ∧ n ≤ 2 ^ (w - 1) - 1

/-! ### Arithmetic helpers -/

/-- `2^k ≥ 1` for all `k`. -/
private theorem pow2_pos (k : Nat) : 2 ^ k ≥ 1 :=
  Nat.one_le_pow k 2 (by omega)

/-- `2^(k+1) = 2^k * 2`. Wrapper around `Nat.pow_succ`. -/
private theorem pow2_succ (k : Nat) : 2 ^ (k + 1) = 2 ^ k * 2 :=
  Nat.pow_succ 2 k

/-- For odd `n` (i.e. `n % 2 = 1`), `n / 2 = (n - 1) / 2`. -/
private theorem odd_div_two (n : Nat) (h_odd : n % 2 = 1) :
    n / 2 = (n - 1) / 2 := by omega

/-- Key arithmetic fact: `(2 * m - 2) / 2 = m - 1` for `m ≥ 1`. -/
private theorem half_double_minus_two (m : Nat) (hm : m ≥ 1) :
    (2 * m - 2) / 2 = m - 1 := by
  have h : 2 * m - 2 = 2 * (m - 1) := by omega
  rw [h, Nat.mul_div_cancel_left _ (by omega : 2 > 0)]

/-! ### Main theorem -/

/-- **Main theorem.** For any valid wNAF digit magnitude `n` with
    window size `w ≥ 2`, the table index `n / 2` is strictly less
    than `2^(w-2)`.

    This is the proof obligation for the `wnaf_table` size reduction:
    a table of `2^(w-2)` entries is sufficient for all valid lookups.

    Proof: `n` is odd and `n ≤ 2^(w-1) - 1`, so
    `n / 2 = (n-1) / 2 ≤ (2^(w-1) - 2) / 2 = 2^(w-2) - 1 < 2^(w-2)`.
-/
theorem wnaf_table_index_bound (n : Nat) (w : Nat) (hw : w ≥ 2)
    (hv : ValidWnafMagnitude n w) :
    n / 2 < 2 ^ (w - 2) := by
  obtain ⟨h_pos, h_odd, h_mag⟩ := hv
  -- n / 2 = (n - 1) / 2  since n is odd
  rw [odd_div_two n h_odd]
  -- (n - 1) / 2 ≤ (2^(w-1) - 2) / 2
  have h_pow_ge : 2 ^ (w - 1) ≥ 2 := by
    calc 2 ^ (w - 1) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 := by decide
  have h_sub : n - 1 ≤ 2 ^ (w - 1) - 2 := by omega
  have h_div_mono : (n - 1) / 2 ≤ (2 ^ (w - 1) - 2) / 2 :=
    Nat.div_le_div_right h_sub
  -- (2^(w-1) - 2) / 2 = 2^(w-2) - 1
  -- Since 2^(w-1) = 2^(w-2) * 2 = 2 * 2^(w-2):
  have h_split : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    have hw2 : w - 1 = (w - 2) + 1 := by omega
    rw [hw2, pow2_succ]
    exact Nat.mul_comm (2 ^ (w - 2)) 2
  rw [h_split] at h_div_mono
  rw [half_double_minus_two (2 ^ (w - 2)) (pow2_pos (w - 2))] at h_div_mono
  omega

/-! ### Concrete instantiation for k256

The k256 crate uses `WNAF_WINDOW = 5`, so the table needs `2^(5-2) = 8`
entries instead of the previous `2^(5-1) = 16`. This halves the point
additions during table construction (8 vs 16 odd multiples computed). -/

example : 2 ^ (5 - 2) = 8 := by decide
example : 2 ^ (5 - 1) = 16 := by decide

/-- For window size 5 (used by k256), any valid digit magnitude
    satisfies `n / 2 < 8`. -/
theorem k256_wnaf_table_index_bound (n : Nat) (hv : ValidWnafMagnitude n 5) :
    n / 2 < 8 :=
  wnaf_table_index_bound n 5 (by omega) hv

end K256.WnafTableBounds
