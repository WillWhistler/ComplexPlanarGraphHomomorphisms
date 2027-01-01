module

public import SymPlGH.Literature.CompactOpeningUnitaryFibreInputs
public import SymPlGH.Literature.CompactOpeningCompletedPositive

/-!
# The completed opening from unitary coordinates

Source square bounds, a unitary central image and faithful source
rows determine the maximal completion of the actual coend. The
fibre contractions and rows of the opening come from the same
unitary coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Matrix ComplexDagger
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open NeutralReconstruction

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
  [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S] [MonoidalLinear ℂ S] [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (dS : MonoidalDagger S) (dC : MonoidalDagger C)
variable (J : S ⥤ Center C) [J.Braided] [(centralImage J).Additive] [(centralImage J).Linear ℂ]
variable (F : S ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Faithful]

variable {m : S → ℕ} (B : ∀ A, Module.Basis (Fin (m A)) ℂ (F.obj A))
variable (preserveFibre : ∀ {A A' : S} (f : A ⟶ A'),
    physicalMapRead F (B A') (B A) (dS.adjoint f) = (physicalMapRead F (B A) (B A') f)ᴴ)
variable (unitaryFibreTensor : ∀ A A', (tensoratorMatrix F B A A')ᴴ * tensoratorMatrix F B A A' = 1)
variable (unitaryFibreUnit : ∀ v : F.obj (𝟙_ S), (η F v : ℂ) =
    star ((B (𝟙_ S)).equivFun (ε F (1 : ℂ))) ⬝ᵥ (B (𝟙_ S)).equivFun v)
variable (preserveSource : ∀ {A A' : S} (f : A ⟶ A'), dC.adjoint ((centralImage J).map f) = (centralImage J).map (dS.adjoint f))
variable (unitarySourceUnit : dC.adjoint (ε (centralImage J)) = η (centralImage J))
variable (unitarySourceTensor : ∀ A A' : S, dC.adjoint (δ (centralImage J) A A') = μ (centralImage J) A A')
variable (unitaryPassage : ∀ (A : S) (W : C), dC.adjoint (centralPassage J A W).hom = (centralPassage J A W).inv)
variable (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, dC.toComplexDagger.SquareBound f r)
variable (sourceRows : ∀ X : C, dC.toComplexDagger.RowState X)
variable {L : Type uJ} {γ : L → S} (D : SectorDecomposition γ) {j : L} (unitSector : γ j ≅ 𝟙_ S)
variable (nonzero : ∀ k, 𝟙 (γ k) ≠ 0)

local notation "K" => daggerFibreOfUnitaryCoordinates dS dC (centralImage J) F B preserveFibre unitaryFibreTensor
  unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor

local notation "Q" => fibrePositive_of_unitaryCoordinates dS F B preserveFibre unitaryFibreTensor unitaryFibreUnit

def openingRowsOfUnitaryCoordinates (X : Opened (centralImage J) F) : (K).daggerOpened.RowState X :=
  expectRowStateOfUnitaryCoordinates dS dC (centralImage J) F B preserveFibre unitaryFibreTensor
    unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor D unitSector
    (fun k => fibreDimension_pos_of_id_ne_zero F B (γ k) (nonzero k)) (sourceRows X)

/-- The maximal C⋆ norm of the dagger coend constructed from the
unitary coordinates of the fibre. -/
def maximalOpeningNormOfUnitaryCoordinates : CStarNorm (K).daggerOpened :=
  maximalOpeningNorm (K) unitaryPassage sourceBounds (Q)
    (openingRowsOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor
      sourceRows D unitSector nonzero)

/-- The monoidal structure on `Opened (centralImage J) F`. -/
noncomputable local instance unitaryCoordinatesOpeningMonoidal : MonoidalCategory (Opened (centralImage J) F) :=
  monoidalOpened J F
/-- The tensor product on `Opened (centralImage J) F` is additive in each variable. -/
local instance unitaryCoordinatesOpeningPreadditive : MonoidalPreadditive (Opened (centralImage J) F) :=
  monoidal_opened_preadditive J F
/-- The tensor product on `Opened (centralImage J) F` is `ℂ`-linear in each variable. -/
local instance unitaryCoordinatesOpeningLinear : MonoidalLinear ℂ (Opened (centralImage J) F) :=
  monoidal_opened_linear J F

include unitaryPassage sourceBounds sourceRows D unitSector nonzero in
/-- The maximal opening norm from unitary coordinates is tensor contractive. -/
theorem maximalOpeningNormOfUnitaryCoordinates_tensorContractive :
    (maximalOpeningNormOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor unitaryPassage sourceBounds
      sourceRows D unitSector nonzero).TensorContractive :=
  maximalOpeningNorm_tensorContractive (K) unitaryPassage sourceBounds (Q)
    (openingRowsOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor
      sourceRows D unitSector nonzero)

/-- The actual algebraic opening maps strongly monoidally to its
maximal completion. -/
@[instance_reducible]
def maximalOpeningInclusionOfUnitaryCoordinates :
    let N := maximalOpeningNormOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor unitaryPassage sourceBounds
      sourceRows D unitSector nonzero
    letI := N.monoidalCompleted (maximalOpeningNormOfUnitaryCoordinates_tensorContractive
      dS dC J F B preserveFibre unitaryFibreTensor unitaryFibreUnit preserveSource unitarySourceUnit
      unitarySourceTensor unitaryPassage sourceBounds sourceRows D unitSector nonzero)
    N.toCompleted.Monoidal :=
  maximalOpeningCompletionInclusion (K) unitaryPassage sourceBounds (Q)
    (openingRowsOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor
      sourceRows D unitSector nonzero)

include unitaryPassage sourceBounds sourceRows D unitSector nonzero in
/-- Adjoint squares in the actual maximal completion are positive endomorphism squares. -/
theorem maximalOpeningNormOfUnitaryCoordinates_adjointSquare :
    let N := maximalOpeningNormOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor unitaryPassage sourceBounds
      sourceRows D unitSector nonzero
    ∀ {X Y : N.Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g :=
  maximalCompletion_adjointSquare_exists (K).daggerOpened
    (fun f => exists_openedSquareBound (K) unitaryPassage sourceBounds (Q) f)
    (openingRowsOfUnitaryCoordinates dS dC J F B preserveFibre unitaryFibreTensor
      unitaryFibreUnit preserveSource unitarySourceUnit unitarySourceTensor
      sourceRows D unitSector nonzero)

end SymPlGH.CompactOpening
