module

public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningFibre
public import SymPlGH.Evaluation.Symmetric.ExtrasComparison

/-!
# The inputs of the opening norm of the palette with field lines on states

Lemma 13.33 and Lemma 17.16 (the central functor from the zero-grade part). At the even fibre of the
palette with field lines on states (`openingSym`), the palette of the unit
component has row states (`openingRows`), a scalar-simple unit (`opening_unit_simple`) and finite Hom spaces on the
plus part (`opening_finite`), and the plus part has the orthogonal sectors of its row states with the unit sector
(`openingSectors`): these are the inputs of the maximal C⋆ norm of the opening of the palette with the extras by the
plus part. The central functor of the plus part passes through the identity comparison with the inclusion of
palettes as the half-braiding by the extras (`opening_hj`), and that comparison is unitary (`openingτ_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.NeutralReconstruction
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter lineProbeCharge)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  openedRightRigid Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid componentLeftRigid
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] projectionInclMonoidal toExtComponentMonoidal CompactOpening.inclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

section Datum

variable (hneutral : ∀ w, ((words w).map (lineProbeCharge L P.hdiag P.scale P.frt P.odd₀ P.lt₀ P.live₀)).prod = 1)

attribute [local instance] openingRule_additive openingRule_linear openingRigid opening_idempotent
  extrasJBraided extrasτ_monoidal extrasJ_additive extrasJ_linear

set_option hygiene false in
/-- The component datum of the palette at the extension by its extras. -/
local notation "χ₀" => stateDatum P words (openingKc P) (openingHG P words hneutral) (openingChar P words hneutral)

set_option hygiene false in
/-- The balanced structure of the grades of the palette, by the curl with the mates. -/
local notation "T₀" => openingT P words hneutral

set_option hygiene false in
/-- The opened grades. -/
local notation "G₀" => (openingGrades P words hneutral).paletteGrades

set_option hygiene false in
/-- The symmetry inputs. -/
local notation "S₀" => openingSym P words hneutral

set_option hygiene false in
/-- The central functor of the plus part into the palette with the extras. -/
local notation "J₀" => extrasJ (openingGrades P words hneutral) T₀ (opening_zero P words hneutral)

set_option hygiene false in
/-- The identity comparison of the central functor of the plus part with the inclusion of palettes. -/
local notation "τ₀" => extrasτ (openingGrades P words hneutral) T₀ (opening_zero P words hneutral)

/-- The symmetric fibre of the opening is faithful. -/
theorem opening_sym_faithful : (S₀).fib.Faithful := (openingSym_spec P words hneutral).1

attribute [local instance] opening_sym_faithful

/-- The row states of the palette of the unit component, by the rows of the component. -/
def openingRows (X : UnitPalette χ₀) : (paletteDagger (χ := χ₀)).toComplexDagger.RowState X :=
  Fibres.rangeRowState X (componentRows χ₀ X.obj.X)

/-- The unit of the opening's unit palette is scalar-simple. -/
theorem opening_unit_simple : ScalarSimple (𝟙_ (UnitPalette χ₀)) :=
  Fibres.range_unit_scalarSimple ((openingKc P).componentDagger χ₀)
    (component_unit_scalarSimple χ₀)

/-- The morphism spaces of the even part of the opening grades are finite-dimensional. -/
theorem opening_finite (X Y : (G₀).Even T₀) : FiniteDimensional ℂ (X ⟶ Y) :=
  palette_full_finiteDimensional χ₀ (opening_fin P words hneutral) ((G₀).evenProperty T₀) X Y

/-- The orthogonal sectors of the plus part, by its row states. -/
def openingSectors :
    OrthogonalSectorDecomposition SimpleSector.obj ((G₀).evenDagger T₀ paletteDagger).toComplexDagger :=
  (G₀).evenOrthogonalSectorsOfEvenRows T₀ paletteDagger
    (fun X => (G₀).evenRowState T₀ paletteDagger (openingRows P words hneutral X.obj)) (opening_finite P words hneutral)

/-- The passage of the central functor of the plus part through the identity comparison is the extras
half-braiding. -/
theorem opening_hj (A : (G₀).Even T₀) (Y : UnitPalette₂ χ₀) :
    (centralPassage J₀ A Y).hom ≫ (Y ◁ (τ₀).hom.app A) =
      ((τ₀).hom.app A ▷ Y) ≫ (hbIso (openingGrades P words hneutral) (opening_zero P words hneutral) A.obj
        (even_grade (openingGrades P words hneutral) T₀ A) Y).hom :=
  extras_passage_hbIso (openingGrades P words hneutral) T₀ (opening_zero P words hneutral) A Y

/-- The identity comparison is unitary. -/
theorem openingτ_unitary (A : (G₀).Even T₀) : (paletteDagger₂ χ₀).adjoint ((τ₀).hom.app A) = (τ₀).inv.app A :=
  extrasτ_unitary (openingGrades P words hneutral) T₀ (opening_zero P words hneutral) A

end Datum

end SymPlGH.Evaluation.Ordinary.Palette
