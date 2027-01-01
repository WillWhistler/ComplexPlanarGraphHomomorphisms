module

public import SymPlGH.Core.SplitPrimeCharacterField
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Positive rational character of a split finite-rank value group

Distinct rational primes encode the free coordinates of a finitely
generated abelian value group. The torsion component is discarded.
The character has strictly positive rational values, and its kernel
is exactly the finite-order subgroup when the torsion factor is finite.
Its values also embed into any fixed characteristic-zero coefficient
field.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G T F : Type*} [CommGroup G] [CommGroup T]
variable [Field F] [CharZero F]
variable (J : Type*) [Fintype J]

/-- Send each free coordinate to an independent positive rational
prime and the torsion component to one. -/
noncomputable def splitPositiveRationalCharacter
    (split : G ≃* (J → Multiplicative ℤ) × T) : G →* ℚˣ where
  toFun g := finiteRationalPrimeCharacter J (split g).1
  map_one' := by simp
  map_mul' first second := by simp [map_mul]

/-- Every value of the split character is a positive rational unit. -/
theorem splitPositiveRationalCharacter_pos
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (g : G) :
    0 < ((splitPositiveRationalCharacter J split g : ℚˣ) : ℚ) :=
  finiteRationalPrimeCharacter_pos J (split g).1

/-- The rational character kills exactly the finite-order elements. -/
theorem splitPositiveRationalCharacter_eq_one_iff
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (g : G) :
    splitPositiveRationalCharacter J split g = 1 ↔
      IsOfFinOrder g := by
  constructor
  · intro h
    have hfree : (split g).1 = 1 := by
      apply finiteRationalPrimeCharacter_injective J
      simpa [splitPositiveRationalCharacter] using h
    have hsplit : IsOfFinOrder (split g) :=
      IsOfFinOrder.prod_iff.mpr
        ⟨by simpa only [hfree] using
            (IsOfFinOrder.one :
              IsOfFinOrder (1 : J → Multiplicative ℤ)),
          isOfFinOrder_of_finite _⟩
    simpa using split.symm.toMonoidHom.isOfFinOrder hsplit
  · intro h
    have hfree := freePart_eq_one_of_finiteOrder J split g h
    simp [splitPositiveRationalCharacter, hfree]

/-- The positive rational character, embedded into an exact field. -/
noncomputable def splitPositiveFieldCharacter
    (split : G ≃* (J → Multiplicative ℤ) × T) : G →* Fˣ :=
  (rationalUnitsToField (F := F)).comp
    (splitPositiveRationalCharacter J split)

/-- The field character is exactly the rational prime product viewed
in the coefficient field. -/
theorem splitPositiveFieldCharacter_value
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (g : G) :
    ((splitPositiveFieldCharacter (F := F) J split g : Fˣ) : F) =
      (((splitPositiveRationalCharacter J split g : ℚˣ) : ℚ) : F) := by
  simp [splitPositiveFieldCharacter,
    rationalUnitsToField, splitPositiveRationalCharacter]

/-- The field-valued lift has the same torsion kernel, since the
rational numbers embed injectively into a characteristic-zero field. -/
theorem splitPositiveFieldCharacter_eq_one_iff
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (g : G) :
    splitPositiveFieldCharacter (F := F) J split g = 1 ↔
      IsOfFinOrder g := by
  constructor
  · intro h
    have hvalue := congrArg (fun unit : Fˣ => (unit : F)) h
    rw [splitPositiveFieldCharacter_value] at hvalue
    have hrational :
        splitPositiveRationalCharacter J split g = 1 := by
      apply Units.val_injective
      apply Rat.cast_injective (α := F)
      simpa using hvalue
    exact (splitPositiveRationalCharacter_eq_one_iff
      J split g).mp hrational
  · intro h
    have hrational := (splitPositiveRationalCharacter_eq_one_iff
      J split g).mpr h
    simp [splitPositiveFieldCharacter, hrational]

/-- Equal field images have exactly the same free coordinates. -/
theorem splitPositiveFieldCharacter_eq_iff
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (first second : G) :
    splitPositiveFieldCharacter (F := F) J split first =
        splitPositiveFieldCharacter (F := F) J split second ↔
      IsOfFinOrder (first / second) := by
  rw [← splitPositiveFieldCharacter_eq_one_iff (F := F) J split]
  rw [map_div, div_eq_one]

end SymPlGH.Core
