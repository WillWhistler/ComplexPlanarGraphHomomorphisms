module

public import Mathlib.GroupTheory.Torsion
public import SymPlGH.Core.MonoidCoordinateClosure
public import SymPlGH.Core.Matrix.MatrixRegularExteriorPower
public import SymPlGH.Core.Matrix.MatrixRationalKernelModel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import SymPlGH.Core.EvenMatrixPolynomialClosure
public import SymPlGH.Core.Matrix.MatrixPolynomialUnitLocus
public import SymPlGH.Core.PositiveMatrixWordClosure
public import SymPlGH.Core.Finite.FiniteHadamardClosureCollision
public import SymPlGH.Core.BoundedMonomialFeatures
public import SymPlGH.Core.Finite.FiniteLinearWordSpan
public import SymPlGH.Core.PolynomialFeatureClosureSpan
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import SymPlGH.Core.BoundedMatrixWordFeatureSamples
/-!
# Torsion-free projective characters

Integer-valued functionals annihilate torsion in any abelian group.
Consequently the degree-zero projective lattice and its quotient by
torsion have exactly the same integer-valued functionals.
-/

@[expose] public section

namespace SymPlGH

/-- Every additive functional into the integers annihilates torsion. -/
theorem integerFunctional_torsion_le_ker
    {G : Type*} [AddCommGroup G] (functional : G →+ ℤ) :
    AddCommGroup.torsion G ≤ functional.ker := by
  intro x hx
  have hmap := AddCommGroup.map_torsion_le functional
    (show functional x ∈
      (AddCommGroup.torsion G).map functional from
      ⟨x, hx, rfl⟩)
  have hbot : AddCommGroup.torsion ℤ = ⊥ :=
    AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance
  rw [hbot] at hmap
  exact hmap

/-- The quotient of an abelian lattice by its torsion subgroup. -/
abbrev torsionFreeCharacterLattice (G : Type*) [AddCommGroup G] :=
  G ⧸ AddCommGroup.torsion G

/-- An integer-valued functional descends uniquely through the
torsion-free quotient. -/
noncomputable def integerFunctionalDescendTorsion
    {G : Type*} [AddCommGroup G] (functional : G →+ ℤ) :
    torsionFreeCharacterLattice G →+ ℤ :=
  QuotientAddGroup.lift (AddCommGroup.torsion G) functional
    (integerFunctional_torsion_le_ker functional)

/-- The functional descended to the torsion-free quotient takes the value `functional x` on the
    class of `x`. -/
@[simp] theorem integerFunctional_descendTorsion_mk
    {G : Type*} [AddCommGroup G] (functional : G →+ ℤ)
    (x : G) :
    integerFunctionalDescendTorsion functional
      (QuotientAddGroup.mk x : torsionFreeCharacterLattice G) =
      functional x := by
  exact QuotientAddGroup.lift_mk' _ _ _

variable {C K T : Type} [Fintype C] [DecidableEq C]
  [Field K] [CharZero K]

end SymPlGH
