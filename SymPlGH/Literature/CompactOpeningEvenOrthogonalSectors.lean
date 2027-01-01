module

public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Literature.CompactOpeningFiniteRegularRows
public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import SymPlGH.Tensor.Category.LinearCategory
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.CategoryTheory.Preadditive.Schur
public import SymPlGH.Literature.NeutralReconstructionOrthogonalSectors
public import SymPlGH.Tensor.Symmetry.Semisimple

/-!
# The orthogonal sector presentation of the actual even subcategory

The neutral projector and the twist are preserved under retracts.
The full even subcategory therefore inherits the finite scalar-simple
sums and the positive row functionals of the source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory MonoidalCategory Limits NeutralReconstruction

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ) (T : G.toStructuralGrading.Balanced)

/-- Restrict the original adjoint to the actual even subcategory. -/
abbrev evenDagger (d : MonoidalDagger C) : MonoidalDagger (G.Even T) :=
  d.fullSubcategory (G.evenProperty T)

/-- The faithful positive ambient row at an even object restricts to the full even category. -/
def evenRowState (d : MonoidalDagger C) {X : G.Even T} (h : d.toComplexDagger.RowState X.obj) :
    (G.evenDagger T d).toComplexDagger.RowState X where
  functional := h.functional.comp ((G.evenProperty T).ι.mapLinearMap ℂ)
  hermitian f := h.hermitian f.hom
  positive Y f := h.positive Y.obj f.hom
  faithful Y f eq := by
    apply (G.evenProperty T).ι.map_injective
    rw [(G.evenProperty T).ι.map_zero]
    exact h.faithful Y.obj f.hom eq

/-- The finite Hom and positive row inputs to the even Deligne theorem also give the
orthogonal sector presentation of that same even source. -/
def evenOrthogonalSectorsOfEvenRows (d : MonoidalDagger C)
    (rows : ∀ X : G.Even T, (G.evenDagger T d).toComplexDagger.RowState X)
    (finite : ∀ X Y : G.Even T, FiniteDimensional ℂ (X ⟶ Y)) :
    OrthogonalSectorDecomposition SimpleSector.obj (G.evenDagger T d).toComplexDagger :=
  OrthogonalSectorDecomposition.ofSemisimpleRows _ rows (fun X =>
    SymPlGH.Tensor.Symmetry.exists_decomposition rows (fun A => finite A A)
      SymPlGH.Tensor.Symmetry.hasProjectionRanges_of_isIdempotentComplete X)

end SymPlGH.CompactOpening.GradeProjectors
