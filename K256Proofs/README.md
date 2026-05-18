# K256Proofs

Lean 4 proofs for optimizations and invariants in the [k256](https://github.com/RustCrypto/elliptic-curves/tree/master/k256) and [group](https://github.com/RustCrypto/group) crates.

Each file proves a specific obligation tied to a Rust commit or PR: a magnitude budget that justifies removing a `normalize_weak`, a refactoring equivalence, or an algorithmic bound.

Requires Lean 4.30.0-rc1 (`leanprover/lean4:v4.30.0-rc1`).

```
lake build
```

## Proof index

### Field arithmetic (`FieldElement5x52`)

| File | What it proves |
|------|---------------|
| [FieldLimbBounds](K256Proofs/FieldLimbBounds.lean) | Per-limb upper-bound lattice for 5x52 limbs. Formalizes the real `mul_inner` precondition (limbs < 2^56) vs the magnitude tracker (M <= 8), proves the magnitude tracker is a sound overapproximation, and shows M <= 16 suffices at the limb level. |
| [BatchInvertVartime](K256Proofs/BatchInvertVartime.lean) | Montgomery batch inversion correctness: the vartime batch inverse returns `w_i` such that `z_i * w_i = 1` for all i, proved by induction on the forward/backward passes. |
| [InvertVartimeEquiv](K256Proofs/InvertVartimeEquiv.lean) | `invert_vartime` is interchangeable with `invert` in vartime call sites. Justifies swapping `to_affine` for `to_affine_vartime` in `schnorr::verify_raw`. |

### Point operations (`ProjectivePoint`)

| File | What it proves |
|------|---------------|
| [ProjectiveDouble](K256Proofs/ProjectiveDouble.lean) | Magnitude budget for `ProjectivePoint::double` (RCB Algorithm 9). Proves the removed `normalize_weak` on `bzz9` is redundant: all downstream `mul`/`square` inputs remain at M <= 8. |
| [AddInPlace](K256Proofs/AddInPlace.lean) | Magnitude budget for the second `bxx9` NW skip in `add_in_place` / `add_mixed_in_place`. `mul_single(B)` output has M = 7 <= 8, so the second NW is redundant. |
| [AddMixedInPlace](K256Proofs/AddMixedInPlace.lean) | Equivalence proof for the `add_mixed_in_place` refactor from `conditional_assign` to per-field `conditional_select`. |
| [AddByz3](K256Proofs/AddByz3.lean) | Magnitude budget for the `byz3` NW skip. Without the NW, byz3 has M = 3 and xz_pairs has M <= 4, both within the mul precondition M <= 8. |

### wNAF scalar multiplication (`group::wnaf`)

| File | What it proves |
|------|---------------|
| [EndomorphismOddMultiples](K256Proofs/EndomorphismOddMultiples.lean) | For any abelian group homomorphism phi, the odd multiples of phi(P) equal phi applied entry-wise to the odd multiples of P. Justifies the `pair_from` optimization that derives the beta-table by per-entry endomorphism instead of a second `build_odd_multiples` call. |
| [WnafTableBounds](K256Proofs/WnafTableBounds.lean) | The wNAF table index `\|d\| / 2` is strictly less than `2^(w-2)` for any valid digit. Proves `2^(w-2)` table entries suffice, halving the previous `2^(w-1)` allocation. Benchmarked at ~24% speedup on k256 schnorr verify. |
