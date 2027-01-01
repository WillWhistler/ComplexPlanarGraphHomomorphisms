module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre
public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordCut
public import SymPlGH.Evaluation.Ordinary.Palette.LineSelection
public import SymPlGH.Evaluation.Ordinary.Palette.LineExtraCodePass
public import SymPlGH.Evaluation.Symmetric.LiftComponent
public import SymPlGH.Evaluation.Symmetric.StructuralPaletteCoordinates
public import SymPlGH.Literature.CompactOpeningUnitaryPaletteSelection

/-!
# The even fibre of the palette with field lines on states

Theorems 17.5 and 17.23 and Lemmas 17.15 and 17.16,
Theorem 13.32, with Lemma 17.9.

For an ordinary sheet in normal form with physical finite raw type, and words of line letters whose blocks have
trivial total probe charge, the palette with field lines on states has the following named data:
* the first opening of the code of the atoms, realized by a linear physical rule (`openingRule`), whose sectors pass
  the extras of the palette (`openingHG`), with a unit character of the extended opening (`openingChar`);
* opened grades labelled by all the points (`openingGrades`), the passage of the extras by the total-grade-one
  blocks (`opening_zero`), the duals by mates, and the curl twist with its square on grade-one objects;
* symmetry inputs with the unitary coordinates of the even fibre and the structural pointed palette of the completed
  second opening (`openingSym`, `openingSym_spec`);
* the central functor of the plus part into the palette with the extras, its adjoint, unit and tensor laws
  (`opening_adjoint`, `opening_unit`, `opening_tensor`) and the unitary passages (`opening_passage`).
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

/-- The point of the copy basis at which the linear physical rule of the code is based. -/
def openingPoint : Fin (copyCoordinates (liftKin L P.hdiag P.scale P.frt)).k :=
  Classical.choose (copyCoordinates (liftKin L P.hdiag P.scale P.frt)).exists_linearPhysicalRule

/-- The linear physical rule of the code of the atoms (Lemma 13.28). -/
def openingRule : PhysicalRule (liftKin L P.hdiag P.scale P.frt) _ (openingPoint P) :=
  Classical.choose
    (Classical.choose_spec (copyCoordinates (liftKin L P.hdiag P.scale P.frt)).exists_linearPhysicalRule)

/-- The opening rule is linear. -/
theorem openingRule_isLinear : (openingRule P).IsLinear :=
  Classical.choose_spec
    (Classical.choose_spec (copyCoordinates (liftKin L P.hdiag P.scale P.frt)).exists_linearPhysicalRule)

/-- The central image of the opening realization is additive. -/
theorem openingRule_additive : (centralImage (openingRule P).realization.J).Additive :=
  (openingRule P).realization_additive (openingRule_isLinear P)

/-- The central image of the opening realization is `ℂ`-linear. -/
theorem openingRule_linear : (centralImage (openingRule P).realization.J).Linear ℂ :=
  (openingRule P).realization_linear (openingRule_isLinear P)

attribute [local instance] openingRule_additive openingRule_linear

/-- The first opening of the code of the atoms Theorem 13.16, over the code alphabet `liftAlph` of the palette files. -/
abbrev openingKc :
    @CodeOpeningData (liftAlph L P.hdiag P.frt) (liftTypedFamily L P.hdiag P.scale P.frt) (liftFamilyInput P) :=
  (openingRule P).realization.toData

include hneutral in
/-- The sectors of the first opening of the code pass the extras of the palette Theorem 13.16. -/
theorem openingHG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P words)
    (t := lineExtraMat P words) ((centralImage (openingKc P).J).obj A) :=
  fun A => (openingRule P).realization.sector_passesExtras
    (lineCodeExtras P words (lineCodePasses_of_neutral P words hneutral)) A

/-- A unit character of the extension of the first opening by the extras of the palette Lemma 13.33. -/
def openingChar :
    letI := ((openingKc P).extensionOfPassing (LineExtra P words) (lineExtraMat P words)
      (openingHG P words hneutral)).openedMonoidal₂
    UnitCharacter ((openingKc P).extensionOfPassing (LineExtra P words) (lineExtraMat P words)
      (openingHG P words hneutral)).openedDagger₂ :=
  Classical.choice ((openingRule P).realization.exists_unitCharacter _)

set_option hygiene false in
/-- The component datum of the palette at the extension by its extras. -/
local notation "χ₀" => stateDatum P words (openingKc P) (openingHG P words hneutral) (openingChar P words hneutral)

/-- Opened grades labelled by all the points Lemmas 17.15 and 17.16. -/
def openingGrades : (openingKc P).OpenedGrades χ₀ :=
  Classical.choose (lift_exists_openedGrades_label L P.hdiag P.scale P.frt (openingRule P) χ₀)

/-- The labelling of the opening grades is surjective. -/
theorem openingGrades_label : Function.Surjective (openingGrades P words hneutral).label :=
  Classical.choose_spec (lift_exists_openedGrades_label L P.hdiag P.scale P.frt (openingRule P) χ₀)

/-- Words of grade zero pass in the opening grades. -/
theorem opening_zero : ZeroGradePasses χ₀ (openingGrades P words hneutral) :=
  lineZeroGradePasses_of_pinch P words (lineCodePasses_of_neutral P words hneutral) hneutral
    (openingRule P).realization χ₀ rfl (openingGrades P words hneutral)

/-- The morphism spaces of the opening component are finite-dimensional. -/
theorem opening_fin (X Y : (openingKc P).Component χ₀) : FiniteDimensional ℂ (X ⟶ Y) :=
  (openingRule P).realization.component_finiteDimensional χ₀ X Y

/-- The rigid structure of the palette of the unit component, the duals by mates. -/
abbrev openingRigid : RigidCategory (UnitPalette χ₀) :=
  letI := paletteMateLeftRigid χ₀ (openingRule P).realization_sectorCurl
  letI := paletteMateRigid χ₀ (openingRule P).realization_sectorCurl
  {}

/-- The unit palette of the opening is idempotent complete. -/
theorem opening_idempotent : IsIdempotentComplete (UnitPalette χ₀) :=
  palette_isIdempotentComplete (componentRows χ₀) (opening_fin P words hneutral)

attribute [local instance] openingRigid opening_idempotent

/-- The balanced structure of the grades of the palette, by the curl with the mates. -/
abbrev openingT : (openingGrades P words hneutral).paletteGrades.toStructuralGrading.Balanced :=
  (openingGrades P words hneutral).paletteMateBalanced χ₀ (openingRule P).realization_sectorCurl
    (componentRows χ₀) (opening_fin P words hneutral)

set_option hygiene false in
/-- The balanced structure of the grades of the palette. -/
local notation "T₀" => openingT P words hneutral

/-- The twist squares to the identity on objects homogeneous of grade one. -/
theorem opening_twist_sq (X : UnitPalette χ₀) (h : (openingGrades P words hneutral).paletteGrades.Homogeneous X 1) :
    (T₀).twist.app X ≫ (T₀).twist.app X = 𝟙 X :=
  (openingGrades P words hneutral).paletteMate_sq χ₀ (openingRule P).realization_sectorCurl (componentRows χ₀)
    (opening_fin P words hneutral) (liftTypedFamily_letterCurlUnitary L P.hdiag P.scale P.frt) X h

/-- The monodromy of the palette as a sum of grade projections, with the phases of the curl balance. -/
theorem opening_monodromy : ∀ X Y : UnitPalette χ₀, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, (T₀).phase a b • (((openingGrades P words hneutral).paletteGrades.projection a).app X ⊗ₘ
      ((openingGrades P words hneutral).paletteGrades.projection b).app Y) :=
  (openingGrades P words hneutral).palette_monodromy

/-- The even fibre of the opening admits symmetry coordinates. -/
theorem openingCoordinates : ∃ S : SymmetryInput (openingGrades P words hneutral).paletteGrades T₀
      (opening_monodromy P words hneutral),
      S.fib.Faithful ∧
      (∀ {X Y : (openingGrades P words hneutral).paletteGrades.Even T₀} (f : X ⟶ Y),
        physicalMapRead S.fib (S.basis Y) (S.basis X)
          (((openingGrades P words hneutral).paletteGrades.evenDagger T₀ paletteDagger).adjoint f) =
          (physicalMapRead S.fib (S.basis X) (S.basis Y) f)ᴴ) ∧
      (∀ X Y, (tensoratorMatrix S.fib S.basis X Y)ᴴ * tensoratorMatrix S.fib S.basis X Y = 1) ∧
      (∀ v : S.fib.obj (𝟙_ ((openingGrades P words hneutral).paletteGrades.Even T₀)),
        (Functor.OplaxMonoidal.η S.fib v : ℂ) =
          star ((S.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε S.fib (1 : ℂ))) ⬝ᵥ
            (S.basis (𝟙_ _)).equivFun v) ∧
      StructuralPointedPalette S :=
  exists_coordinates_structuralPointedPalette (paletteDagger (χ := χ₀))
    (lift_palette_evenUnitaryCoordinates L P.hdiag P.scale P.frt (openingRule P) χ₀ (openingGrades P words hneutral))
    (opening_twist_sq P words hneutral)
    (fun g => (openingGrades P words hneutral).palette_exists_homogeneous (componentRows χ₀) g)

/-- The symmetry inputs with the unitary coordinates of the even fibre Theorem 13.32. -/
def openingSym : SymmetryInput (openingGrades P words hneutral).paletteGrades T₀ (opening_monodromy P words hneutral) :=
  Classical.choose (openingCoordinates P words hneutral)

set_option hygiene false in
/-- The symmetry inputs. -/
local notation "S₀" => openingSym P words hneutral

/-- The symmetric fibre of the opening is faithful and reads every even map physically. -/
theorem openingSym_spec :
    (S₀).fib.Faithful ∧
      (∀ {X Y : (openingGrades P words hneutral).paletteGrades.Even T₀} (f : X ⟶ Y),
        physicalMapRead (S₀).fib ((S₀).basis Y) ((S₀).basis X)
          (((openingGrades P words hneutral).paletteGrades.evenDagger T₀ paletteDagger).adjoint f) =
          (physicalMapRead (S₀).fib ((S₀).basis X) ((S₀).basis Y) f)ᴴ) ∧
      (∀ X Y, (tensoratorMatrix (S₀).fib (S₀).basis X Y)ᴴ * tensoratorMatrix (S₀).fib (S₀).basis X Y = 1) ∧
      (∀ v : (S₀).fib.obj (𝟙_ ((openingGrades P words hneutral).paletteGrades.Even T₀)),
        (Functor.OplaxMonoidal.η (S₀).fib v : ℂ) =
          star (((S₀).basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε (S₀).fib (1 : ℂ))) ⬝ᵥ
            ((S₀).basis (𝟙_ _)).equivFun v) ∧
      StructuralPointedPalette S₀ :=
  Classical.choose_spec (openingCoordinates P words hneutral)

attribute [local instance] extrasJBraided extrasτ_monoidal

set_option hygiene false in
/-- The central functor of the plus part into the palette with the extras (Lemma 17.16). -/
local notation "J₀" => extrasJ (openingGrades P words hneutral) T₀ (opening_zero P words hneutral)

/-- The unit law of the central functor of the plus part for the dagger of the palette with the extras. -/
theorem opening_unit : (paletteDagger₂ χ₀).adjoint (Functor.LaxMonoidal.ε (centralImage J₀)) =
    Functor.OplaxMonoidal.η (centralImage J₀) :=
  extras_paletteUnit (openingGrades P words hneutral) T₀ (opening_zero P words hneutral)

/-- The adjoint law of the central functor of the plus part for the daggers. -/
theorem opening_adjoint {X Y : (openingGrades P words hneutral).paletteGrades.Even T₀} (f : X ⟶ Y) :
    (paletteDagger₂ χ₀).adjoint ((centralImage J₀).map f) =
      (centralImage J₀).map ((paletteDagger.fullSubcategory
        ((openingGrades P words hneutral).paletteGrades.evenProperty T₀)).adjoint f) :=
  extras_paletteAdjoint (openingGrades P words hneutral) T₀ (opening_zero P words hneutral) f

/-- The tensor law of the central functor of the plus part for the dagger of the palette with the extras. -/
theorem opening_tensor (A B : (openingGrades P words hneutral).paletteGrades.Even T₀) :
    (paletteDagger₂ χ₀).adjoint (Functor.OplaxMonoidal.δ (centralImage J₀) A B) =
      Functor.LaxMonoidal.μ (centralImage J₀) A B :=
  extras_paletteTensor (openingGrades P words hneutral) T₀ (opening_zero P words hneutral) A B

/-- The passages of the central functor of the plus part are unitary: they are the half-braidings by the extras. -/
theorem opening_passage (X : (openingGrades P words hneutral).paletteGrades.Even T₀) (Y : UnitPalette₂ χ₀) :
    (paletteDagger₂ χ₀).adjoint (centralPassage J₀ X Y).hom = (centralPassage J₀ X Y).inv :=
  hbIso_unitary (openingGrades P words hneutral) (opening_zero P words hneutral) X.obj
    (even_grade (openingGrades P words hneutral) T₀ X) Y

end Datum

end SymPlGH.Evaluation.Ordinary.Palette
