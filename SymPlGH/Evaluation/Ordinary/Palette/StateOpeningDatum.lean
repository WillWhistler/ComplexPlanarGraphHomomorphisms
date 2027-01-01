module

public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningNorm
public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningSelection

/-!
# The opening datum of the palette with field lines on states

Theorems 13.32 and 17.5 and Lemmas 17.15, 17.16 and 17.27,
with Lemmas 17.7, 17.8, 17.9 and 17.16.

For an ordinary sheet in normal form with physical finite raw type, and words of line letters whose blocks have
trivial total probe charge, the palette with field lines on states has an opening datum (`stateOpening_elim`):
* the first opening of the code of the atoms, realized by a linear physical rule, whose sectors pass the extras of
  the palette (the code passes them, `lineCodePasses_of_neutral`), with a unit character of the extended opening;
* opened grades labelled by all the points, and the passage of the extras by the total-grade-one blocks;
* symmetry inputs with the unitary coordinates of the even fibre and the structural pointed palette of the completed
  second opening at the same inputs (`exists_coordinates_structuralPointedPalette`); its neutral kernel is trivial
  or a transparent fermion Lemma 17.16;
* the central functor of the plus part into the palette with the extras, the dagger fibre of the unitary
  coordinates, unitary passages and comparison, the maximal tensor-contractive C⋆ norm of the opening
  (`GradeProjectors.fullEvenPaletteOpeningNorm`), and a selected orbit of the completion of its projections
  (`GradeProjectors.selectEvenCompletedPaletteOfSourceCurl`), with the square roots of positive endomorphisms of
  the completed projections (`fullEvenPaletteOpeningNorm_squares`, `readingCut_projectionSquares`) and its labels
  the images of the structural labels (`GradeProjectors.selectEvenCompletedPaletteOfSourceCurl_labels_obj`).
The selection with its square roots and labels holds for all symmetry inputs, central functors and comparisons
(`openingSelection_elim`), and is taken at the datum of the physical rule.
The datum is stated as an elimination principle: every proposition that holds for all data with these properties
holds. Its components are the binders of the palette files; the identities that pin them to the constructed datum
(the dagger fibre of the coordinates, the passage of the central functor as the extras half-braiding, the unitary
comparison, finite Hom spaces of the unit component, and the square of the twist on grade-one objects) are
hypotheses of the continuation.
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

attribute [local instance] opening_sym_faithful

set_option maxHeartbeats 1700000 in
include hneutral in
/-- **The opening datum of the palette with field lines on states** (Theorems 17.5 and 17.23 and Lemma 17.16). -/
theorem stateOpening_elim {p : Prop}
    (k : ∀ (Kc : @CodeOpeningData (liftAlph L P.hdiag P.frt) (liftTypedFamily L P.hdiag P.scale P.frt)
        (liftFamilyInput P))
      (hG : ∀ A, PassesExtras (Φ := liftTypedFamily L P.hdiag P.scale P.frt) (E := LineExtra P words)
        (t := lineExtraMat P words) ((centralImage Kc.J).obj A))
      (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
        UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂),
      LetterDuals (liftAlph L P.hdiag P.frt) →
      (liftFamilyInput P).code = codePK P.atoms →
      (liftFamilyInput P).reader = codeReader P.atoms →
      (liftTypedFamily L P.hdiag P.scale P.frt).passage.c pair pair =
        crossing (liftAlph L P.hdiag P.frt) (codeCross P.tri (codePK P.atoms)) pair pair →
      LineCodePasses P words →
      ∀ (G : Kc.OpenedGrades (stateDatum P words Kc hG char)), Function.Surjective G.label →
      ∀ (hZ : ZeroGradePasses (stateDatum P words Kc hG char) G)
      [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
      [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))],
      (∀ X Y : Kc.Component (stateDatum P words Kc hG char), FiniteDimensional ℂ (X ⟶ Y)) →
      ∀ {T' : G.paletteGrades.toStructuralGrading.Balanced}
      {monodromy : ∀ X Y : UnitPalette (stateDatum P words Kc hG char), (β_ X Y).hom ≫ (β_ Y X).hom =
        ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
      (Ssym : SymmetryInput G.paletteGrades T' monodromy), StructuralPointedPalette Ssym →
      (∀ X : UnitPalette (stateDatum P words Kc hG char), G.paletteGrades.Homogeneous X 1 →
        T'.twist.app X ≫ T'.twist.app X = 𝟙 X) →
      Ssym.fib.Faithful →
      ∀ (fibreAdjoint : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          physicalMapRead Ssym.fib (Ssym.basis Y) (Ssym.basis X)
            ((G.paletteGrades.evenDagger T' paletteDagger).adjoint f) =
          (physicalMapRead Ssym.fib (Ssym.basis X) (Ssym.basis Y) f)ᴴ)
        (fibreTensor : ∀ X Y,
          (tensoratorMatrix Ssym.fib Ssym.basis X Y)ᴴ * tensoratorMatrix Ssym.fib Ssym.basis X Y = 1)
        (fibreUnit : ∀ v : Ssym.fib.obj (𝟙_ (G.paletteGrades.Even T')),
          (Functor.OplaxMonoidal.η Ssym.fib v : ℂ) =
            star ((Ssym.basis (𝟙_ _)).equivFun (Functor.LaxMonoidal.ε Ssym.fib (1 : ℂ))) ⬝ᵥ
              (Ssym.basis (𝟙_ _)).equivFun v)
        {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]
        (Kf : DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib)
        (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
          (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (centralPassage J' X Y).hom =
            (centralPassage J' X Y).inv)
        (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T') ⋙
          paletteInclusion (stateDatum P words Kc hG char)) [NatTrans.IsMonoidal τ.hom],
      (∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ (stateDatum P words Kc hG char)),
        (centralPassage J' A Y).hom ≫ (Y ◁ τ.hom.app A) =
          (τ.hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom) →
      (∀ A, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (τ.hom.app A) = τ.inv.app A) →
      ∀ (hA : ∀ {X Y : G.paletteGrades.Even T'} (f : X ⟶ Y),
          (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint ((centralImage J').map f) =
            (centralImage J').map ((paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T')).adjoint f))
        (hU : (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint (Functor.LaxMonoidal.ε (centralImage J')) =
          Functor.OplaxMonoidal.η (centralImage J'))
        (hT : ∀ A B, (paletteDagger₂ (stateDatum P words Kc hG char)).adjoint
          (Functor.OplaxMonoidal.δ (centralImage J') A B) = Functor.LaxMonoidal.μ (centralImage J') A B),
      @Eq (DaggerFibre (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib) Kf
        (daggerFibreOfUnitaryCoordinates (paletteDagger.fullSubcategory (G.paletteGrades.evenProperty T'))
          (paletteDagger₂ (stateDatum P words Kc hG char)) (centralImage J') Ssym.fib Ssym.basis
          fibreAdjoint fibreTensor fibreUnit hA hU hT) →
      ∀ (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
        (S : CompletedOrbitSelection (completedProjectionNorm N)
          (InvertibleLabel (Karoubi (Opened (centralImage (G.paletteGrades.evenCenter T')) Ssym.fib)))),
        (∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
          ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f =
            g ≫ (completedProjectionNorm N).dagger.adjoint g) →
        (∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
          ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (G.paletteGrades.evenCenter T'))
            (centralImage J') (paletteInclusion (stateDatum P words Kc hG char)) τ Ssym.fib)).obj x.obj)) → p) :
    p :=
  openingSelection_elim P words (openingKc P) (openingHG P words hneutral) (openingChar P words hneutral)
    (openingGrades P words hneutral) S₀ (openingSym_spec P words hneutral).2.1
    (openingSym_spec P words hneutral).2.2.1 (openingSym_spec P words hneutral).2.2.2.1
    (opening_passage P words hneutral) τ₀ (opening_adjoint P words hneutral) (opening_unit P words hneutral)
    (opening_tensor P words hneutral) (palette₂Rows ((openingRule P).realization.component₂UnitState χ₀))
    (openingSectors P words hneutral).toSectorDecomposition
    (SimpleSector.ofScalarSimpleIso _ ((G₀).evenUnit_scalarSimple T₀ (opening_unit_simple P words hneutral))).symm
    (fun k => k.scalar_simple.id_ne_zero)
    (extras_passage (openingGrades P words hneutral) T₀ (opening_zero P words hneutral))
    (opening_twist_sq P words hneutral)
    ((openingGrades P words hneutral).palette_exists_homogeneous (componentRows χ₀))
    (opening_unit_simple P words hneutral) (opening_finite P words hneutral) (openingRows P words hneutral)
    (fun f => Fibres.range_squareBound (componentRows χ₀) (opening_fin P words hneutral) f)
    (palette_braiding_unitary χ₀) (palette₂_cover χ₀)
    (fun X _ => (openingGrades P words hneutral).paletteMate_canonical χ₀ (openingRule P).realization_sectorCurl
      (componentRows χ₀) (opening_fin P words hneutral) X)
    (palette₂_unit_live χ₀)
    (k (openingKc P) (openingHG P words hneutral) (openingChar P words hneutral) (codeDuals _ _)
      rfl rfl rfl (lineCodePasses_of_neutral P words hneutral) (openingGrades P words hneutral)
      (openingGrades_label P words hneutral) (opening_zero P words hneutral) (opening_fin P words hneutral) S₀
      (openingSym_spec P words hneutral).2.2.2.2 (opening_twist_sq P words hneutral)
      (opening_sym_faithful P words hneutral) (openingSym_spec P words hneutral).2.1
      (openingSym_spec P words hneutral).2.2.1 (openingSym_spec P words hneutral).2.2.2.1 _
      (opening_passage P words hneutral) τ₀ (opening_hj P words hneutral)
      (openingτ_unitary P words hneutral) (opening_adjoint P words hneutral) (opening_unit P words hneutral)
      (opening_tensor P words hneutral) rfl)

end Datum

end SymPlGH.Evaluation.Ordinary.Palette
