module

public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateFiberSum
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq
public import Mathlib.Algebra.Group.Ext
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
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors

/-!
# Descending a finite additive character through a subgroup quotient

A complex additive character that is trivial on a subgroup descends
to the additive quotient, with exact values on quotient classes.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- View a complex additive character as a homomorphism into the
additive copy of the complex unit group. -/
noncomputable def groupCopyCharacterUnitHom
    (χ : AddChar G ℂ) : G →+ Additive ℂˣ where
  toFun g := Additive.ofMul
    (Units.mk0 (χ g) (χ.val_isUnit g).ne_zero)
  map_zero' := by
    apply Units.val_injective
    simp
  map_add' := by
    intro x y
    apply Units.val_injective
    change χ (x + y) = χ x * χ y
    exact χ.map_add_eq_mul x y

/-- A character trivial on a subgroup descends through its additive
quotient, and the descended value at a represented class is literal. -/
noncomputable def groupCopyCharacterQuotient
    (R : AddSubgroup G) (χ : AddChar G ℂ)
    (htrivial : ∀ r ∈ R, χ r = 1) :
    AddChar (G ⧸ R) ℂ := by
  let φ := groupCopyCharacterUnitHom χ
  have hker : R ≤ φ.ker := by
    intro r hr
    rw [AddMonoidHom.mem_ker]
    apply Units.val_injective
    change χ r = 1
    exact htrivial r hr
  let φbar := QuotientAddGroup.lift R φ hker
  exact {
    toFun := fun c => (Additive.toMul (φbar c)).val
    map_zero_eq_one' := by simp [φbar]
    map_add_eq_mul' := by
      intro x y
      simp [map_add]
  }

/-- A character trivial on a subgroup descends to the quotient. -/
theorem groupCopyCharacterQuotient_mk
    (R : AddSubgroup G) (χ : AddChar G ℂ)
    (htrivial : ∀ r ∈ R, χ r = 1)
    (g : G) :
    groupCopyCharacterQuotient R χ htrivial
        (QuotientAddGroup.mk' R g) = χ g := by
  change χ g = χ g
  rfl

end SymPlGH.Core
