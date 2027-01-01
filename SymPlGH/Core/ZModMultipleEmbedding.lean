module

public import Mathlib.Data.ZMod.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Multiples within a residue group

Multiplication by a fixed positive factor embeds the smaller
residue group into the matching multiples in the larger group.
-/

@[expose] public section

namespace SymPlGH.Core

variable {factor small period : ℕ} (size : factor * small = period)

/-- Multiplication by the factor, from `ZMod small` into `ZMod period`. -/
def zmodMultiple : ZMod small →+ ZMod period :=
  ZMod.lift small
    ⟨(AddMonoidHom.mulLeft (factor : ZMod period)).comp (Int.castAddHom (ZMod period)), by
      change (factor : ZMod period) * ((small : ℤ) : ZMod period) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, size, ZMod.natCast_self]⟩

/-- The multiple embedding sends the cast of `a` to `factor * a` in `ZMod period`. -/
theorem zmodMultiple_natCast (a : ℕ) :
    zmodMultiple size (a : ZMod small) = (factor : ZMod period) * a := by
  rw [← Int.cast_natCast a, zmodMultiple, ZMod.lift_coe]
  simp

/-- The multiple embedding is injective. -/
theorem zmodMultiple_injective (factorPos : 0 < factor) (smallPos : 0 < small) :
    Function.Injective (zmodMultiple size) := by
  let _ : NeZero small := ⟨smallPos.ne'⟩
  intro a b equal
  have cast : zmodMultiple size (a.val : ZMod small) = zmodMultiple size (b.val : ZMod small) := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact equal
  rw [zmodMultiple_natCast, zmodMultiple_natCast, ← Nat.cast_mul, ← Nat.cast_mul] at cast
  have large := (ZMod.natCast_eq_natCast_iff _ _ _).mp cast
  rw [← size] at large
  have reduced := large.mul_left_cancel' factorPos.ne'
  apply ZMod.val_injective small
  change a.val % small = b.val % small at reduced
  simpa only [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] using reduced

/-- If `target` and `degree` agree modulo `factor`, the multiple embedding of `(target -
    degree).val / factor` is `target - degree` in `ZMod period`. -/
theorem zmodMultiple_divDifference (periodPos : 0 < period) (target degree : ℕ)
    (sameGrade : target % factor = degree % factor) :
    zmodMultiple size ((((target : ZMod period) - degree).val / factor : ℕ) : ZMod small) =
      (target : ZMod period) - degree := by
  let _ : NeZero period := ⟨periodPos.ne'⟩
  let difference : ZMod period := (target : ZMod period) - degree
  have divides : factor ∣ period := ⟨small, size.symm⟩
  let reduce := ZMod.castHom divides (ZMod factor)
  have zero : reduce difference = 0 := by
    change reduce ((target : ZMod period) - degree) = 0
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr sameGrade
  have divisible : factor ∣ difference.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast reduce, ZMod.natCast_zmod_val]
    exact zero
  change zmodMultiple size ((difference.val / factor : ℕ) : ZMod small) = difference
  rw [zmodMultiple_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' divisible, ZMod.natCast_zmod_val]

end SymPlGH.Core
