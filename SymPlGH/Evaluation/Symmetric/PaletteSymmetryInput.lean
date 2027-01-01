module

public import SymPlGH.Evaluation.Symmetric.PaletteExchanged
public import SymPlGH.Evaluation.Symmetric.ComponentInputs
public import SymPlGH.Tensor.Symmetry.SymmetryInputCoordinates

/-!
# The symmetry inputs of the palette of a unit component

See Section 17. On the palette
of a unit component, with the duals by mates and the curl twist, the inputs of the even unitary
coordinates are all supplied: the braiding is unitary, the rows and square bounds are those of
the ranges of the component rows, the unit is scalar-simple, the Hom spaces of the even part are
finite-dimensional, the twist is the curl and squares to the identity on grade one when the curl
of the strand letter is unitary, and every even object has cups exchanged by the symmetry. With a
generator of the even part into whose powers every scalar simple maps nontrivially, this gives
the symmetry inputs of the palette with the unitary coordinates of its even fibre
(`OpenedGrades.palette_evenUnitaryCoordinates`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence
attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] componentRightRigid componentLeftRigid
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear IdempotentCompletion.leftRigid IdempotentCompletion.rightRigid
attribute [local instance] paletteProjectionMonoidal

variable (letter : Φ.LetterCurlUnitary) (sectorCurl : K.SectorCurl)
  (fin : ∀ X Y : K.Component χ, FiniteDimensional ℂ (X ⟶ Y)) (G : K.OpenedGrades χ)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

include fin in
/-- The Hom spaces of a full subcategory of the palette are finite-dimensional. -/
theorem palette_full_finiteDimensional (P : ObjectProperty (UnitPalette χ))
    (X Y : P.FullSubcategory) : FiniteDimensional ℂ (X ⟶ Y) := by
  have := Fibres.range_finiteDimensional (K.componentDagger χ).toComplexDagger fin X.obj Y.obj
  let L : (X ⟶ Y) →ₗ[ℂ] (X.obj ⟶ Y.obj) :=
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective L fun f g h => ObjectProperty.hom_ext _ h

include letter in
/-- **The symmetry inputs of the palette with the unitary coordinates of its even fibre**
(for Lemma 17.16), for a generator of the even part into whose powers
every scalar simple maps nontrivially. -/
theorem OpenedGrades.palette_evenUnitaryCoordinates :
    letI := paletteMateLeftRigid χ sectorCurl
    haveI := palette_isIdempotentComplete (componentRows χ) fin
    letI := paletteMateRigid χ sectorCurl
    ∀ (V0 : G.paletteGrades.Even (G.paletteMateBalanced χ sectorCurl (componentRows χ) fin)),
      Tensor.Symmetry.SimpleRetracts V0 →
    Tensor.Symmetry.EvenUnitaryCoordinates G.paletteGrades
      (G.paletteMateBalanced χ sectorCurl (componentRows χ) fin) G.palette_monodromy
      paletteDagger := by
  let _ := paletteMateLeftRigid χ sectorCurl
  have _ := palette_isIdempotentComplete (componentRows χ) fin
  let _ := paletteMateRigid χ sectorCurl
  intro V0 gen
  exact Tensor.Symmetry.evenUnitaryCoordinates_of_powers G.paletteGrades
    (G.paletteMateBalanced χ sectorCurl (componentRows χ) fin) G.palette_monodromy paletteDagger
    (palette_braiding_unitary χ)
    (fun f => Fibres.range_squareBound (componentRows χ) fin f)
    (fun P => Fibres.rangeRowState P (componentRows χ P.obj.X))
    (palette_full_finiteDimensional χ fin _)
    (Fibres.range_unit_scalarSimple (K.componentDagger χ) (component_unit_scalarSimple χ))
    V0 gen
    (G.palette_exchanged χ sectorCurl (componentRows χ) fin V0)
    (G.paletteMate_sq χ sectorCurl (componentRows χ) fin letter)
    (fun X _ => G.paletteMate_canonical χ sectorCurl (componentRows χ) fin X)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
