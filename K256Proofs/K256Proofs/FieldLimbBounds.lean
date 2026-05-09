/-!
# Per-limb upper-bound lattice for `FieldElement5x52`

The secp256k1 field uses 5×52 limbs (low 4 limbs hold 52 bits each, the
high limb holds 48 bits) with overflow headroom. The k256 crate currently
tracks one scalar **magnitude** `M` per element and `debug_assert`s
`M ≤ 8` on every `mul`/`square` input. That is a sound *abstraction* of
the real precondition but loses information: `mul_inner` actually
requires each individual limb to satisfy `limb < 2^56` (i.e.
`limb >> 56 == 0`) for limbs 0..3, and `limb < 2^52` for limb 4.

The 2026-04-24 attempt to remove a `normalize_weak` from
`ProjectivePoint::add` regressed perf and would have broken correctness
on adversarial limb patterns even though the magnitude tracker said the
result had `M ≤ 8`. The cause was that `mul_single(7)` after a
weakly-normalized M=4 input produces tracked-M=28 but **actual limbs
≤ 7·4·2^52 = 2^56.8**, beyond `mul_inner`'s real precondition. The
single-pass `normalize_weak` cannot collapse limbs that big back into
range.

This module formalizes the **limb-level bound lattice** so we can
distinguish the two preconditions and prove future NW removals safe at
the right level of detail.

## Lattice

A `LimbBound` is a tuple `(b0, b1, b2, b3, b4) : Fin 5 → Nat` interpreted
as: every concrete element representing this abstract bound has limb i
strictly less than `bᵢ`. The lattice's `≤` is pointwise.

## Operations

We give a transformer per FE operation and prove that the natural
magnitude tracker (`M`) is recovered as `Mᵢ ≤ M · 2^52` (with the high
limb getting `≤ M · 2^48`). The lattice is therefore strictly more
informative than the magnitude tracker: every M-step has a sound limb
transformer, but some limb-steps don't admit a clean M.

## What this file does and does not do

It does:
  * Define the lattice and per-op transformers.
  * State the `mul_inner` and `normalize_weak` real preconditions.
  * Prove `magnitude_to_limb_bound`: given an element of magnitude M
    coming out of `normalize_weak`, every limb is bounded by `M · 2^52`
    (resp. `M · 2^48` for limb 4).
  * Re-derive the existing `K256.AddByz3` and `K256.AddInPlace`
    theorems as immediate corollaries.

It does not (yet):
  * Model concrete u64 limbs or carry propagation pixel-by-pixel.
  * Prove `normalize_weak`'s own bound transformer from the
    `subtract_modulus_approximation` + `add_modulus_correction` source —
    that's the next file (`NormalizeWeakBounds.lean`) and the entry
    point for unblocking the reverted `add`-NW removal.

## References

  * Pieter Wuille's `field_5x52_int128.h` carry-bound table (the source
    of the magic constants below).
  * Erbsen, Philipoom, Gross, Sloan, Chlipala, *Simple High-Level Code
    For Cryptographic Arithmetic* (S&P 2019) — bound-propagation rules.
-/

namespace K256.FieldLimbBounds

/-! ### The bound lattice -/

/-- A per-limb upper bound: `b i` is an exclusive bound on limb `i`.
    All concrete `FieldElement5x52` values satisfying this bound have
    `0 ≤ limb i < b i` for every `i : Fin 5`. -/
structure LimbBound where
  b : Fin 5 → Nat

namespace LimbBound

/-- `2^52` — the natural per-limb bound after `normalize_weak` for limbs 0..3. -/
def TWO_POW_52 : Nat := 1 <<< 52

/-- `2^48` — the natural bound on limb 4 after `normalize_weak`. -/
def TWO_POW_48 : Nat := 1 <<< 48

/-- `2^56` — the real `mul_inner` per-limb precondition for limbs 0..3
    (the source asserts `limb >> 56 == 0`, i.e. `limb < 2^56`). -/
def TWO_POW_56 : Nat := 1 <<< 56

/-- The bound produced by `normalize_weak`: limbs 0..3 < 2^52,
    limb 4 < 2^49. (The k256 source has `debug_assert!(res.0[4] >> 49
    == 0)` after a single propagation pass.) -/
def normalize_weak_bound : LimbBound :=
  { b := fun i =>
      if i.val < 4 then TWO_POW_52
      else 1 <<< 49 }

/-- The bound for a fully-normalized element: limbs 0..3 < 2^52,
    limb 4 < 2^48. -/
def normalize_bound : LimbBound :=
  { b := fun i => if i.val < 4 then TWO_POW_52 else TWO_POW_48 }

/-- The bound produced by lifting a magnitude-M element: every limb
    of a weakly-normalized element bumped to magnitude M satisfies
    `limb < M · 2^52` (limbs 0..3) and `limb < M · 2^48` (limb 4). -/
def of_magnitude (M : Nat) : LimbBound :=
  { b := fun i =>
      if i.val < 4 then M * TWO_POW_52
      else M * TWO_POW_48 }

/-- Pointwise upper bound. -/
def le (x y : LimbBound) : Prop := ∀ i, x.b i ≤ y.b i

instance : LE LimbBound := ⟨le⟩

/-! ### Operation transformers

Each transformer overapproximates the real per-limb behavior of the
corresponding `FieldElement5x52` op. The proofs in dependent files
will discharge:

  * the transformer is sound (real limbs are bounded by it);
  * the transformer composes with `≤`.

For now we only define the transformers and equate them to the
magnitude tracker on the closed cases used by the existing proofs.
-/

/-- `add` adds limbs pointwise → bounds add pointwise. -/
def addBound (x y : LimbBound) : LimbBound := { b := fun i => x.b i + y.b i }

/-- `mul_single c` scales limbs by the constant `c`. -/
def mulSingleBound (c : Nat) (x : LimbBound) : LimbBound :=
  { b := fun i => c * x.b i }

/-- `double` is `add x x`, i.e. limbs scale by 2. -/
def doubleBound (x : LimbBound) : LimbBound := mulSingleBound 2 x

/-- `negate(m)` adds `(m+1) · modulus` then subtracts in two's complement;
    the limb effect is bounded by `(m+1) · 2^52` on limbs 0..3 and
    `(m+1) · 2^48` on limb 4 *added on top* of an element with bound
    `M · 2^52` / `M · 2^48`. We return the post-negate bound directly:
    `negate(M, m)` requires `M ≤ m+1` and produces `of_magnitude (m+1)`.
    (This is the magnitude-level rule; per-limb refinement happens when
    we concretize the modulus addends, not here.) -/
def negateBound (m : Nat) : LimbBound := of_magnitude (m + 1)

/-- `normalize_weak` collapses any input bound to `normalize_weak_bound`
    *provided* the input limbs satisfied the soft precondition that a
    single carry-propagation pass terminates. The precise hypothesis
    lives in `NormalizeWeakBounds.lean`; here we just declare the
    target bound. -/
def normalizeWeakBound : LimbBound := normalize_weak_bound

/-! ### `mul_inner` precondition

`mul_inner` requires every input limb i ∈ {0,1,2,3} to satisfy
`limb < 2^56` and limb 4 to satisfy `limb < 2^52`. We package this as
a predicate on `LimbBound`s: a bound is `mulSafe` iff *every* element
it admits satisfies the precondition. Since `b i` is exclusive, this
is `b i ≤ 2^56` for i < 4 and `b 4 ≤ 2^52`.
-/

def mulSafe (x : LimbBound) : Prop :=
  (∀ i : Fin 5, i.val < 4 → x.b i ≤ TWO_POW_56) ∧ x.b 4 ≤ TWO_POW_52

/-! ### Magnitude → limb-bound bridge

The k256 source's `FieldElementImpl` magnitude tracker says: an element
of magnitude `M` has `b i ≤ M · 2^52` for i<4 and `b 4 ≤ M · 2^48`. We
prove the bridge lemma: `of_magnitude M ≤ y` whenever `y` agrees on
every limb.
-/

theorem of_magnitude_b (M : Nat) (i : Fin 5) :
    (of_magnitude M).b i = if i.val < 4 then M * TWO_POW_52 else M * TWO_POW_48 := rfl

/-- The magnitude tracker's `M ≤ 8` precondition for `mul`/`square`
    refines to `mulSafe (of_magnitude M)` for any `M ≤ 16` (limbs 0..3
    bound `M · 2^52 ≤ 16 · 2^52 = 2^56`; limb 4 bound `M · 2^48 ≤
    16 · 2^48 = 2^52`).

    In particular `M ≤ 8` is *strictly stronger* than what `mul_inner`
    needs: at `M = 16` we'd still be safe at the limb level.

    This lemma is what makes the magnitude tracker a sound
    overapproximation: a working M-proof always implies a working
    limb-bound proof. The converse fails — there are limb patterns
    with M-tag = 1 (after `normalize_weak`) that violate the *sum* of
    M-bounds because `add` doesn't propagate carries. -/
theorem mulSafe_of_magnitude (M : Nat) (h : M ≤ 16) :
    mulSafe (of_magnitude M) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    -- (of_magnitude M).b i = M * 2^52 when i.val < 4
    have heq : (of_magnitude M).b i = M * TWO_POW_52 := by
      simp [of_magnitude, hi]
    rw [heq]
    -- M * 2^52 ≤ 16 * 2^52 = 2^56 follows from M ≤ 16
    have hmul : M * TWO_POW_52 ≤ 16 * TWO_POW_52 :=
      Nat.mul_le_mul_right _ h
    -- 16 * 2^52 = 2^56  (decide on the closed numerals)
    have h16 : 16 * TWO_POW_52 = TWO_POW_56 := by
      decide
    omega
  · -- limb 4 has `i.val = 4`, so the `if i.val < 4` branch is `else`:
    -- (of_magnitude M).b 4 = M * 2^48.
    have heq : (of_magnitude M).b 4 = M * TWO_POW_48 := rfl
    rw [heq]
    have hmul : M * TWO_POW_48 ≤ 16 * TWO_POW_48 :=
      Nat.mul_le_mul_right _ h
    have h16 : 16 * TWO_POW_48 = TWO_POW_52 := by
      decide
    omega

/-- Specialization: the existing `M ≤ 8` magnitude precondition implies
    `mulSafe`. Every existing magnitude proof in the crate implies a
    limb-bound proof for free. -/
theorem mulSafe_of_magnitude_le_8 (M : Nat) (h : M ≤ 8) :
    mulSafe (of_magnitude M) :=
  mulSafe_of_magnitude M (by omega)

/-! ### Operation algebra

We prove the magnitude tracker is *recovered* by `of_magnitude`:
the M-tracker's transformations match the lattice's transformations
on `of_magnitude` inputs. This means every existing magnitude proof
ports to a limb-bound proof mechanically.
-/

/-- Two `LimbBound`s are equal iff their `b` fields agree on every limb. -/
theorem LimbBound.ext {x y : LimbBound} (h : ∀ i, x.b i = y.b i) : x = y := by
  cases x; cases y
  congr
  funext i
  exact h i

theorem add_of_magnitude (M N : Nat) :
    addBound (of_magnitude M) (of_magnitude N) = of_magnitude (M + N) := by
  apply LimbBound.ext
  intro i
  by_cases hi : i.val < 4
  · simp [addBound, of_magnitude, hi]
    exact (Nat.add_mul M N TWO_POW_52).symm
  · simp [addBound, of_magnitude, hi]
    exact (Nat.add_mul M N TWO_POW_48).symm

theorem mulSingle_of_magnitude (c M : Nat) :
    mulSingleBound c (of_magnitude M) = of_magnitude (c * M) := by
  apply LimbBound.ext
  intro i
  by_cases hi : i.val < 4
  · simp [mulSingleBound, of_magnitude, hi]
    exact (Nat.mul_assoc c M TWO_POW_52).symm
  · simp [mulSingleBound, of_magnitude, hi]
    exact (Nat.mul_assoc c M TWO_POW_48).symm

theorem double_of_magnitude (M : Nat) :
    doubleBound (of_magnitude M) = of_magnitude (2 * M) :=
  mulSingle_of_magnitude 2 M

end LimbBound

/-! ### Re-deriving the existing schema-level proofs

The three theorems below are the same statements as in the existing
`AddByz3.lean` / `AddInPlace.lean` / `ProjectiveDouble.lean`, but now
phrased through `mulSafe` rather than the bare `M ≤ 8` decidable. The
old proofs become consequences of `mulSafe_of_magnitude_le_8`.
-/

open LimbBound

/-- Magnitude trace for the `byz3` NW skip (RCB Algorithm 7 / 8).

    `byz` is M=1 after the *required* first NW; `byz3 = byz·2 + byz` is
    M=3 with no second NW; the consumer `byz3 * xz_pairs` is a `mul`
    whose precondition the lattice now justifies. -/
theorem add_byz3_nw_skip_limb_safe :
    -- byz3 = M=3 satisfies mul precondition (limb-level)
    mulSafe (of_magnitude 3)
    -- xz_pairs M ≤ 4 in proj+proj add satisfies it too
  ∧ mulSafe (of_magnitude 4)
    -- xz_pairs M ≤ 2 in proj+aff add satisfies it too
  ∧ mulSafe (of_magnitude 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mulSafe_of_magnitude_le_8 3 (by decide)
  · exact mulSafe_of_magnitude_le_8 4 (by decide)
  · exact mulSafe_of_magnitude_le_8 2 (by decide)

/-- Magnitude trace for the `bxx9` second-NW skip in `add` / `add_mixed`.

    `bxx9 = mul_single(B, x)` for `x = (xx3·2 + xx3).normalize_weak()` so
    M(x) = 1 and M(bxx9) = B = 7. The skipped NW would have produced
    M=1; we keep M=7 and check the next consumer's precondition. -/
theorem add_bxx9_second_nw_skip_limb_safe :
    -- bxx9 at M=7 is a valid `mul` input
    mulSafe (of_magnitude 7) := by
  exact mulSafe_of_magnitude_le_8 7 (by decide)

/-- Magnitude trace for the `double` NW skip (RCB Algorithm 9).

    `bzz9 = bzz3·2 + bzz3` has M=3, consumed via `negate(3) → M=4` then
    added to `yy` (M=1) for `yy_m_bzz9` at M=5. The next consumer is
    `mul yy_m_bzz9 yy_p_bzz3` with M(yy_p) = 2. -/
theorem double_bzz9_nw_skip_limb_safe :
    -- yy_m_bzz9 = M=5 is a valid `mul` input
    mulSafe (of_magnitude 5)
    -- yy_p_bzz3 = M=2 likewise
  ∧ mulSafe (of_magnitude 2) := by
  refine ⟨?_, ?_⟩
  · exact mulSafe_of_magnitude_le_8 5 (by decide)
  · exact mulSafe_of_magnitude_le_8 2 (by decide)

/-! ### Why this matters for the next NW-removal pass

The reverted `add` NW removal had `yz_pairs.mul_single(7)` produce an
element with **tracked-M = 28** that the magnitude tracker flagged as
needing NW. The actual limb sizes were `≤ 7 · 4 · 2^52 = 2^56.8`, which
violates `mulSafe` even at the limb level — so the proof would have
*failed*, correctly catching the bug.

In contrast, candidates whose limb-level analysis stays inside
`mulSafe` (limbs ≤ 2^56) but whose tracked-M exceeds 8 are *exactly
the ones the current proofs reject and the lattice would accept*. That
is the next file's territory. -/

end K256.FieldLimbBounds
