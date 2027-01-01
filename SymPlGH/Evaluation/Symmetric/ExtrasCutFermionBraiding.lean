module

public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermionObj
public import SymPlGH.Evaluation.Symmetric.ExtrasCentralTensor
public import SymPlGH.Evaluation.Symmetric.FermionCutSelection
public import SymPlGH.Evaluation.Symmetric.CutFermionBraided
public import SymPlGH.Evaluation.Symmetric.Notation

/-!
# The braided fermion at the pointed cut category of the palette with the extras

See Lemma 17.16 and Section 17. The fermion of the pointed cut category built from a neutral fermion
label of the completed
second opening is the image of that label at the cut, the left and right actions of the unit endomorphisms agree on
its image in the orbit quotient, and it carries a fermion half-braiding for its square
(`exists_extrasBraidedCutFermion`): the half-braidings by the extras of the neutral palette objects are unitary
(`hbIso_unitary`), transparent (`extras_transparent`), images of the self-braidings on themselves
(`extras_hbIso_self`), and the maps of the palette and the tensor and unit comparisons of the inclusion of palettes
commute with them (`extrasCentralMap`, `extrasCentralμ`, `extrasCentralε`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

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

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G)
  [RigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette χ, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

local notation "Ev" => GradeProjectors.evenCenter G.paletteGrades T'
open scoped Notation.DO_M
set_option quotPrecheck false in
set_option hygiene false in
local notation "Hx" => mapOpened (centralImage (Ev)) (centralImage J') (paletteInclusion χ) τ Ssym.fib
set_option quotPrecheck false in
set_option hygiene false in
local notation "img" Y => (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (Hx)).obj Y)
attribute [local instance] orbitFibreResolves

local notation "DKo" => GradeProjectors.karoubi (GradeProjectors.opened (Ev) Ssym.fib G.paletteGrades
  (GradeProjectors.evenCenter_neutral G.paletteGrades T'))




set_option maxHeartbeats 3300000 in
include hZ in
/-- **The braided fermion at the pointed cut category of the palette with the extras** (Lemma 17.16 and Section 17): the
image at the cut of the neutral fermion label, with agreeing left and right actions of the unit endomorphisms on its
image in the orbit quotient and a fermion half-braiding for its square. -/
theorem exists_extrasBraidedCutFermion
    {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ χ)} [J'.Braided]
    {dE : MonoidalDagger (G.paletteGrades.Even T')}
    (Kf : DaggerFibre dE (paletteDagger₂ χ) (centralImage J') Ssym.fib)
    (passageUnitary : ∀ (X : G.paletteGrades.Even T') (Y : UnitPalette₂ χ),
      (paletteDagger₂ χ).adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
    (τ : centralImage J' ≅ centralImage (Ev) ⋙ paletteInclusion χ)
    [NatTrans.IsMonoidal τ.hom]
    (hJ : ∀ (A : G.paletteGrades.Even T') (Y : UnitPalette₂ χ),
      (centralPassage J' A Y).hom ≫ (Y ◁ τ.hom.app A) =
        (τ.hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T' A) Y).hom)
    (N : CStarNorm (DO).toComplexDagger) [N.TensorContractive]
    {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (M) Ab)
    (squares : ∀ {X Y : (M).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    (hTZ : CutTransparentScalars G.paletteGrades T' Ssym.fib J' Kf passageUnitary N S)
    {Tk : (GradeProjectors.toStructuralGrading (DKo)).Balanced}
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (Ev)) Ssym.fib)))
    (hf : (GradeProjectors.toStructuralGrading (DKo)).NeutralFermion Tk
        (openedKaroubiUnit_scalarSimple (Ev) Ssym.fib) fl) :
    ∃ cf : CutFermion S squares, cf.obj = orbitCompletedCut S (img fl.obj) ∧ OrbitUnitCentral S (img fl.obj) ∧
      cf.Braided := by
  have hUnit : G.paletteGrades.Homogeneous (𝟙_ (UnitPalette χ)) 1 := (𝟙_ (G.paletteGrades.Even T')).property.1
  have hη : ∀ U : UnitPalette₂ χ, (Functor.OplaxMonoidal.η (paletteInclusion χ) ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((extrasHalfBraiding G hZ (𝟙_ (UnitPalette χ)) (extras_grade_of_homogeneous G hUnit)).β U).hom ≫
        (U ◁ Functor.OplaxMonoidal.η (paletteInclusion χ)) :=
    fun U => by
      have h := central_inv (Functor.Monoidal.εIso (paletteInclusion χ))
        (bX := fun U => (𝟙_ (Center (UnitPalette₂ χ))).snd.β U)
        (bY := fun U => (extrasCentral G hZ (𝟙_ (UnitPalette χ)) (extras_grade_of_homogeneous G hUnit)).snd.β U)
        (fun U => (extrasCentralε G hZ (extras_grade_of_homogeneous G hUnit)).comm U) U
      beta_reduce at h
      rw [Functor.Monoidal.εIso_inv, Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom] at h
      exact h
  have h := exists_braidedCutFermion_of_label_braided (dE := dE) (pD := paletteDagger₂ χ)
    G.paletteGrades T' Ssym.fib (paletteInclusion χ) J' τ
    (extras_passage_of_hbIso G hZ T' τ hJ) Kf passageUnitary N S
    (fun X hX => extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX))
    (fun _ hX B => extras_transparent G hZ T' τ hJ hX B)
    (fun hX hX' s U => (extrasCentralMap G hZ (extras_grade_of_homogeneous G hX)
      (extras_grade_of_homogeneous G hX') s).comm U)
    (fun hX hX' hXX' U => (extrasCentralμ G hZ _ _ (extras_grade_of_homogeneous G hX)
      (extras_grade_of_homogeneous G hX') (extras_grade_of_homogeneous G hXX')).comm U)
    (fun B U => (hJ B U).symm)
    (⟨squares⟩ : CompletedSquareRoots (M)) hTZ (openedKaroubiUnit_scalarSimple (Ev) Ssym.fib) fl hf
    (fun X hX => extras_hbIso_self G hZ X (extras_grade_of_homogeneous G hX))
    (fun X hX U => hbIso_unitary G hZ X (extras_grade_of_homogeneous G hX) U)
    hUnit hη
  obtain ⟨cf, h1, h2, h3⟩ := h
  refine ⟨cf, ?_, ?_, ?_⟩
  · convert h1 using 6
  · convert h2 using 6
  · exact h3

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
