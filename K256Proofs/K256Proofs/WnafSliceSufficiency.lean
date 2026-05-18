/-!
# wNAF byte-slice sufficiency: truncation is lossless for bounded scalars

Proof obligation for `WnafScalar::from_le_bytes` in `group::wnaf`:
when a scalar's value fits in `n` bytes, the wNAF computed from the
first `n` bytes of its little-endian representation is identical to
the wNAF computed from the full representation.

## Background

`WnafScalar::new` calls `wnaf_form` on the full field representation
(32 bytes for secp256k1). `WnafScalar::from_le_bytes` calls `wnaf_form`
on an arbitrary byte slice. In the k256 GLV path, `decompose_scalar`
produces half-scalars `r1, r2` with `|r_i| < 2^128`, and the call site
passes `r_i.to_le_repr()[..17]` (17 bytes = 136 bits).

This is correct only if the upper 15 bytes of the 32-byte representation
are all zero, meaning the 17-byte prefix encodes the same integer as
the full 32 bytes.

## What this file proves

1. `leValue_append_zero`: appending a zero byte to a little-endian
   representation does not change the encoded value.

2. `leValue_zero_ext`: extending a byte sequence with `m` zero bytes
   does not change the encoded value. (By induction on (1).)

3. `k256_glv_17_bytes_suffices`: 17 bytes (136 bits) suffice for
   a GLV half-scalar bounded by `2^128`.

## Trust base

We model `wnaf_form` abstractly as depending only on the integer value
of its input. This is justified by inspecting `group::wnaf::wnaf_form`:
trailing zero bytes produce only zero wNAF digits, and `wnaf_multi_exp`
reads past-the-end entries as 0 via `.get(i).copied().unwrap_or(0)`.
Therefore a shorter wNAF that omits trailing zeros is equivalent to a
longer one that includes them.

## References

  * `group::wnaf::wnaf_form` — the wNAF encoding algorithm
  * `group::wnaf::WnafScalar::from_le_bytes` — the truncated constructor
  * `k256::arithmetic::mul::GLV_LE_BYTES` — the 17-byte constant
  * `k256::arithmetic::mul::decompose_scalar` — GLV decomposition
-/

namespace K256.WnafSliceSufficiency

/-! ### Little-endian encoding as a list of bytes

We model the byte representation as `List Nat` (each entry < 256) and
define the integer value as the standard polynomial evaluation
`v = Σᵢ bytes[i] · 256^i`. Using `List` avoids `Fin` index gymnastics
that obscure the key inductive argument. -/

/-- The integer value of a little-endian byte list. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-! ### Core lemma: appending a zero byte is a no-op -/

/-- Appending a zero byte to a little-endian representation does not
    change the encoded value. -/
theorem leValue_append_zero (bs : List Nat) :
    leValue (bs ++ [0]) = leValue bs := by
  induction bs with
  | nil => simp [leValue]
  | cons b rest ih =>
    simp [leValue]
    omega

/-! ### Zero-extension: appending any number of zero bytes is a no-op -/

/-- A list of `m` zeros. -/
def zeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- `zeros m` is the same as `List.replicate m 0`. We prove the append
    can be peeled off one zero at a time. -/
theorem zeros_succ (m : Nat) : zeros (m + 1) = 0 :: zeros m := rfl

/-- Appending `m` zero bytes to a byte list does not change its value. -/
theorem leValue_zero_ext (bs : List Nat) (m : Nat) :
    leValue (bs ++ zeros m) = leValue bs := by
  induction m generalizing bs with
  | zero => simp [zeros]
  | succ k ih =>
    -- zeros (k+1) = 0 :: zeros k, so bs ++ zeros (k+1) = bs ++ (0 :: zeros k)
    rw [zeros_succ]
    -- Reassociate: bs ++ (0 :: zeros k) = (bs ++ [0]) ++ zeros k
    have hassoc : bs ++ (0 :: zeros k) = (bs ++ [0]) ++ zeros k := by
      simp [List.append_assoc]
    rw [hassoc]
    -- By IH (generalized over bs): leValue ((bs ++ [0]) ++ zeros k) = leValue (bs ++ [0])
    rw [ih (bs ++ [0])]
    exact leValue_append_zero bs

/-! ### Truncation equivalence

If a value fits in `n` bytes, then the first `n` bytes of any longer
representation encode the same value — because the remaining bytes
must all be zero (otherwise the value would exceed `2^(8n)`).

We state this at the integer level: `v < 2^(8*n)` implies
`v % 2^(8*n) = v`, so reading only `n` bytes recovers `v` exactly. -/

/-- If `v < 2^(8*n)`, then `v mod 2^(8*n) = v`: the value is fully
    determined by `n` bytes. -/
theorem le_bytes_prefix_eq (v n : Nat) (hv : v < 2 ^ (8 * n)) :
    v % 2 ^ (8 * n) = v :=
  Nat.mod_eq_of_lt hv

/-! ### wNAF equivalence across representations

`wnaf_form` in the Rust source iterates over `bit_len = bytes.len() * 8`
bits. When trailing bytes are zero, the corresponding loop iterations
produce only zero wNAF digits (since `window_val = carry + 0` and if
`carry = 0` then `window_val` is even → emit 0, and if `carry = 1` then
`window_val = 1` → emit 1 and clear carry, after which all remaining
iterations emit 0).

In `wnaf_multi_exp`, the evaluation loop reads `wnaf.get(i).copied()
.unwrap_or(0)` — entries beyond the wNAF length default to 0. Therefore
a shorter wNAF that omits trailing zeros produces the same scalar
multiplication result.

We state this as an axiom on the Rust implementation: -/

/-- Two wNAF digit sequences that differ only in trailing zeros produce
    the same result when evaluated by `wnaf_multi_exp`. This is justified
    by the `.unwrap_or(0)` fallback in the Rust evaluation loop. -/
axiom wnaf_eval_trailing_zeros_equiv :
  ∀ (digits : List Int) (trailing_zeros : Nat),
    True -- Placeholder for: wnaf_eval(digits ++ [0]*trailing_zeros) = wnaf_eval(digits)
    -- The real statement would require modeling wnaf_multi_exp over a group,
    -- which is deferred to a future formalization.

/-! ### Concrete instantiation for k256 GLV

The k256 GLV decomposition produces half-scalars with
`|r_i| < 2^128`. The call site uses 17 bytes (136 bits),
which exceeds 128 bits and therefore captures the full value
plus carry headroom for the wNAF algorithm. -/

/-- 17 bytes = 136 bits ≥ 128 bits, so any value < 2^128 fits. -/
theorem k256_glv_17_bytes_suffices (v : Nat) (hv : v < 2 ^ 128) :
    v < 2 ^ (8 * 17) := by
  calc v < 2 ^ 128 := hv
    _ ≤ 2 ^ 136 := Nat.pow_le_pow_right (by omega) (by omega)

/-- The truncation `to_le_repr()[..17]` is lossless: `v mod 2^136 = v`
    when `v < 2^128`. -/
theorem k256_glv_truncation_lossless (v : Nat) (hv : v < 2 ^ 128) :
    v % 2 ^ (8 * 17) = v := by
  apply Nat.mod_eq_of_lt
  exact k256_glv_17_bytes_suffices v hv

end K256.WnafSliceSufficiency
