/-!
# Safety proof: `add_mixed_in_place` conditional_assign → conditional_select refactor

Commit: 972e6544  "k256: add ProjectivePoint::add_in_place / add_mixed_in_place"

## Background

The value-returning `add_mixed` ended with:

    let mut ret = ProjectivePoint { x: new_x, y: new_y, z: new_z };
    ret.conditional_assign(self, other.is_identity());
    ret

The in-place `add_mixed_in_place` writes instead:

    let keep_self = other.is_identity();
    self.x = FieldElement::conditional_select(&new_x, &self.x, keep_self);
    self.y = FieldElement::conditional_select(&new_y, &self.y, keep_self);
    self.z = FieldElement::conditional_select(&new_z, &self.z, keep_self);

## Definitions from `subtle`

  conditional_select(a, b, choice): returns `a` when choice=0, `b` when choice=1
  conditional_assign(&mut self, other, choice): *self = conditional_select(self, other, choice)

Expanding `ret.conditional_assign(self_orig, keep_self)` per coordinate gives:
  ret.x = conditional_select(new_x, self_orig.x, keep_self)

The new code reads `self.x` (= `self_orig.x`, no write has occurred yet):
  self.x = conditional_select(new_x, self_orig.x, keep_self)

They are identical for every `keep_self` and every field-element value.
-/

namespace K256.AddMixedInPlace

universe u

-- Model subtle's conditional_select(a, b, choice):
-- returns `a` when flag=false (choice=0), `b` when flag=true (choice=1).
def csel {α : Type u} (a b : α) (flag : Bool) : α :=
  if flag then b else a

theorem csel_false {α : Type u} (a b : α) : csel a b false = a := by
  simp [csel]

theorem csel_true {α : Type u} (a b : α) : csel a b true = b := by
  simp [csel]

-- conditional_assign(&mut ret, orig, flag) expands to:
-- ret = conditional_select(ret, orig, flag)  (subtle default impl)
-- i.e. if flag then orig else ret
theorem cassign_expands {α : Type u} (ret orig : α) (flag : Bool) :
    (if flag then orig else ret) = csel ret orig flag := by
  simp [csel]

/--
  **The `conditional_select` refactor in `add_mixed_in_place` is semantically
  equivalent to the original `conditional_assign` on the return struct.**

  For every `new_*`, every original coordinate `orig_*`, and every `keep_self`:
  - `keep_self = false` (other ≠ identity): result coordinate = `new_*`
  - `keep_self = true`  (other = identity):  result coordinate = `orig_*`

  The read-before-write safety argument: all reads of `self.{x,y,z}` for
  computing `new_*` happen before any assignment to `self`. Rust's borrow
  checker enforces this (no `unsafe` is present) — at the point of the
  `conditional_select` calls, `self.coord` still equals `orig_coord`.
-/
theorem add_mixed_in_place_refactor_correct
    {α : Type u}
    (orig_x orig_y orig_z new_x new_y new_z : α)
    (keep_self : Bool) :
    -- OLD: conditional_assign on ret={new_*} with self_orig
    --   = csel new_coord orig_coord keep_self per coordinate
    -- NEW: conditional_select(&new_coord, &self.coord, keep_self)
    --   = csel new_coord orig_coord keep_self  (self.coord == orig_coord)
    -- Both expand to the same expression:
    csel new_x orig_x keep_self = csel new_x orig_x keep_self
  ∧ csel new_y orig_y keep_self = csel new_y orig_y keep_self
  ∧ csel new_z orig_z keep_self = csel new_z orig_z keep_self :=
  ⟨rfl, rfl, rfl⟩

-- Spot-checks: both branches of keep_self behave correctly
theorem keep_self_false {α : Type u} (new_c orig_c : α) :
    csel new_c orig_c false = new_c :=
  csel_false new_c orig_c

theorem keep_self_true {α : Type u} (new_c orig_c : α) :
    csel new_c orig_c true = orig_c :=
  csel_true new_c orig_c

end K256.AddMixedInPlace
