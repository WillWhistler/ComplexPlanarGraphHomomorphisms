module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic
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
# Replacing the free coordinates of a finite-value group

A torsion-phase map and an integer-exponent map determine a
multiplicative replacement at any tuple of nonzero field values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {G K J : Type*} [Group G] [Field K] [Fintype J]

/-- Keep the phase coordinate and replace each free generator by a
chosen nonzero field value. -/
def phaseExponentReplacementHom
    (phase : G →* Kˣ)
    (exponent : G →* (J → Multiplicative ℤ))
    (z : J → Kˣ) : G →* Kˣ where
  toFun g := phase g * ∏ j : J, z j ^ (exponent g j).toAdd
  map_one' := by
    simp
  map_mul' a b := by
    have hcoordinate (j : J) :
        (exponent a j * exponent b j).toAdd =
          (exponent a j).toAdd + (exponent b j).toAdd := rfl
    simp only [map_mul, Pi.mul_apply, hcoordinate, zpow_add]
    rw [Finset.prod_mul_distrib]
    ac_rfl

/-- The replacement homomorphism sends `g` to its phase times the free coordinates raised to its
    exponents. -/
theorem phaseExponentReplacementHom_val
    (phase : G →* Kˣ)
    (exponent : G →* (J → Multiplicative ℤ))
    (z : J → Kˣ) (g : G) :
    ((phaseExponentReplacementHom phase exponent z g : Kˣ) : K) =
      (phase g : K) *
        ∏ j : J, (z j : K) ^ (exponent g j).toAdd := by
  simp [phaseExponentReplacementHom, Units.val_zpow_eq_zpow_val]

/-- The value of a product of units is the product of their values. -/
theorem unitListProd_val (xs : List Kˣ) :
    xs.prod.val = (xs.map Units.val).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.prod_cons, List.map_cons, Units.val_mul]
      rw [ih]

/-- The underlying value of a product of subgroup units is the product of their underlying values. -/
theorem subgroupUnitListProd_val
    (H : Subgroup Kˣ) (xs : List H) :
    xs.prod.val.val =
      (xs.map (fun x => x.val.val)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.prod_cons, List.map_cons,
        Subgroup.coe_mul, Units.val_mul]
      rw [ih]

end SymPlGH
