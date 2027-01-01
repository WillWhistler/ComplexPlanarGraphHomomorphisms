module

public import SymPlGH.Problem.AllOnesComponentGenerators
public import SymPlGH.Core.PositiveLaurentChartDensity

/-!
# Positive rational density in an all-ones component

The positive matrices belong to the original affine component.
The Laurent chart expresses their entries as positive rational
numbers in the given field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Matrix

variable {X K : Type} [Field K] [CharZero K]

/-- Entrywise positivity witnessed by rational numbers mapped into
the field of the matrix. -/
def IsPositiveRationalMatrix (A : Matrix X X K) : Prop :=
  ∀ i j, ∃ r : ℚ, 0 < r ∧ (r : K) = A i j

/-- The positive rational matrices of the family are dense in its all-ones component. -/
theorem closure_positiveRationalMatrices_allOnesComponent
    [Fintype X] [FiniteDimensional ℚ K]
    (F R : Set (Matrix X X K)) (ones : frameOnes ∈ F)
    (closed : @IsClosed _ (matrixFrameTopology X K) F)
    (hadamard : ∀ A ∈ F, ∀ B ∈ F, A ⊙ B ∈ F)
    (source : R ⊆ F) (dense : F ⊆ @closure _ (matrixFrameTopology X K) R) :
    let Y := matrixAllOnesComponent F ones
    @closure _ (matrixFrameTopology X K) {A ∈ Y | IsPositiveRationalMatrix A} = Y := by
  intro Y
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology (X × X) K
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  let E := matrixFrameCoordinatesHomeomorph (X := X) (K := K)
  let S := unitTuplesIn (matrixCoordinates '' (Y ∩ R))
  obtain ⟨_, _, _, _, read⟩ :=
    exists_finite_hadamard_generators_allOnesComponent F R ones closed hadamard source dense
  have closedImage : polynomialClosure (E '' Y) = E '' Y :=
    (isClosed_affinePolynomialTopology_iff _).mp
      (E.isClosedMap Y (matrixAllOnesComponent_isClosed F ones closed))
  have irredImage : IsIrreducible (E '' Y) :=
    (matrixAllOnesComponent_isIrreducible F ones).image E E.continuous.continuousOn
  have oneImage : 1 ∈ E '' Y := ⟨frameOnes, frameOnes_mem_matrixAllOnesComponent F ones, rfl⟩
  have positiveImage :
      E '' {A ∈ Y | IsPositiveRationalMatrix A} =
        {x ∈ E '' Y | ∀ ij, ∃ r : ℚ, 0 < r ∧ (r : K) = x ij} := by
    ext x
    constructor
    · rintro ⟨A, ⟨hA, rational⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, fun ij => rational ij.1 ij.2⟩
    · rintro ⟨⟨A, hA, rfl⟩, rational⟩
      exact ⟨A, ⟨hA, fun i j => rational (i, j)⟩, rfl⟩
  apply E.injective.image_injective
  rw [E.image_closure, positiveImage, affinePolynomialTopology_closure_eq]
  exact polynomialClosure_positiveRationals_of_saturatedRelations
    (E '' Y) closedImage irredImage oneImage S read

end SymPlGH.TwoSorted
