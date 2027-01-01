module

public import SymPlGH.Evaluation.Symmetric.CutUnitSpanCut
public import SymPlGH.Evaluation.Symmetric.ExtrasCutFermionBraiding
public import SymPlGH.Evaluation.Symmetric.FermionSelectionCutRes
public import SymPlGH.Evaluation.Symmetric.ReadingCutNeutralSpan

/-!
# Central points of the image of a neutral palette object at the pointed cut category

See Lemma 17.16. For a palette object of grade one whose opened image is neutral, the half-braidings by the
extras are transparent, natural, monoidal and unital and invert the passages of the plus part. So the points of its
image at the pointed cut category are spanned by points central for the half-braiding of the unit and the image of its
half-braiding by the extras, with endomorphisms of the unit as coefficients (`extrasCut_unitSpan`), from the
resolution of its image by the unit and the pointless image of the neutral fermion label.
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
attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G)
  [RigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  {T' : G.paletteGrades.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : UnitPalette χ, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T'.phase a b • ((G.paletteGrades.projection a).app X ⊗ₘ (G.paletteGrades.projection b).app Y)}
  (Ssym : SymmetryInput G.paletteGrades T' monodromy)

local notation "Ev" => GradeProjectors.evenCenter G.paletteGrades T'

local notation "DKs" => GradeProjectors.karoubi (GradeProjectors.opened (Ev) Ssym.fib G.paletteGrades
  (GradeProjectors.evenCenter_neutral G.paletteGrades T'))

/-- **The half-braidings by the extras are natural** in the objects of grade one. -/
theorem extrasHB_map {X X' : UnitPalette χ} (hX : G.paletteGrades.Homogeneous X 1)
    (hX' : G.paletteGrades.Homogeneous X' 1) (s : X ⟶ X') (U : UnitPalette₂ χ) :
    ((paletteInclusion χ).map s ▷ U) ≫ ((extrasHalfBraiding G hZ X' (extras_grade_of_homogeneous G hX')).β U).hom =
      ((extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX)).β U).hom ≫ (U ◁ (paletteInclusion χ).map s) :=
  (extrasCentralMap G hZ (extras_grade_of_homogeneous G hX) (extras_grade_of_homogeneous G hX') s).comm U

set_option maxHeartbeats 400000 in
/-- **The half-braidings by the extras are monoidal**: the tensor comparison of the inclusion of palettes carries the
tensor of the half-braidings by the extras to the half-braiding by the extras of the tensor. -/
theorem extrasHB_mul {X X' : UnitPalette χ} (hX : G.paletteGrades.Homogeneous X 1)
    (hX' : G.paletteGrades.Homogeneous X' 1) (hXX' : G.paletteGrades.Homogeneous (X ⊗ X') 1) (U : UnitPalette₂ χ) :
    (Functor.LaxMonoidal.μ (paletteInclusion χ) X X' ▷ U) ≫
        ((extrasHalfBraiding G hZ (X ⊗ X') (extras_grade_of_homogeneous G hXX')).β U).hom =
      ((Center.tensorObj ⟨(paletteInclusion χ).obj X, extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX)⟩
          ⟨(paletteInclusion χ).obj X', extrasHalfBraiding G hZ X' (extras_grade_of_homogeneous G hX')⟩).2.β U).hom ≫
        (U ◁ Functor.LaxMonoidal.μ (paletteInclusion χ) X X') :=
  (extrasCentralμ G hZ _ _ (extras_grade_of_homogeneous G hX) (extras_grade_of_homogeneous G hX')
    (extras_grade_of_homogeneous G hXX')).comm U

set_option maxHeartbeats 1500000 in
include hZ in
/-- **The points of the image of a neutral palette object of grade one at the pointed cut category are spanned by
central points** (Section 17): points central for the half-braiding of the unit and the image of the
half-braiding by the extras, with endomorphisms of the unit as coefficients. -/
theorem extrasCut_unitSpan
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
    (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
    {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)
    (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (Ev)) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    {X : UnitPalette χ} (hX : G.paletteGrades.Homogeneous X 1)
    (hXn : ((DKs).projection 1).app ((toKaroubi (Opened (centralImage (Ev)) Ssym.fib)).obj
      ((inclusion (centralImage (Ev)) Ssym.fib).obj X)) = 𝟙 _) :
    ∃ (n : ℕ) (u : Fin n → (𝟙_ (OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
        S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) ⟶
          (paletteOrbitCut Kf passageUnitary N S).obj ((paletteInclusion χ).obj X))),
      (∀ l, CentralHom unitHB (readingCutHB Kf passageUnitary N S
        (extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX)) (extras_transparent G hZ T' τ hJ hX)) (u l)) ∧
      ∀ x : 𝟙_ (OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
          S.labels.unitIso S.labels.tensorIso S.point) ⟶ (paletteOrbitCut Kf passageUnitary N S).obj
            ((paletteInclusion χ).obj X),
        ∃ w : Fin n → (𝟙_ (OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
          S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) ⟶ 𝟙_ (OrbitCut (completedProjectionNorm N)
            S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point)),
          x = ∑ l, w l ≫ u l := by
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
  have hpas := extras_passage_of_hbIso G hZ T' τ hJ
  have r := neutral_resolution_fermion Ssym hS hf _ hXn
  exact readingCut_unitSpan_of_neutralFermion Ssym (paletteInclusion χ) J' τ Kf passageUnitary N S hpas
    (fun X hX => extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX))
    (fun _ hX B => extras_transparent G hZ T' τ hJ hX B)
    (fun hX hX' s U => extrasHB_map G hZ hX hX' s U) (fun hX hX' hXX' U => extrasHB_mul G hZ hX hX' hXX' U)
    (fun B U => (hJ B U).symm) (fun X hX => extras_hbIso_self G hZ X (extras_grade_of_homogeneous G hX))
    hUnit hη fl hf hX r

set_option maxHeartbeats 1500000 in
include hZ in
/-- **The arrows from a braided cut fermion to the image of a neutral palette object of grade one are spanned by
central arrows** (Section 17): the cut fermion of the neutral fermion label has, on the same object, a
cut fermion with a fermion half-braiding for its square and a family of arrows central for it and the image of the
half-braiding by the extras, spanning all arrows over the endomorphisms of the fermion. -/
theorem extrasCut_fermionSpan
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
    (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [N.TensorContractive]
    (S : CompletedOrbitSelection (completedProjectionNorm N)
      (InvertibleLabel (Karoubi (Opened (centralImage (Ev)) Ssym.fib))))
    (hS : StructuralPointedPalette Ssym)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (Ev)) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (hL : ∀ x, S.labels.obj x = (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (Ev)) (centralImage J') (paletteInclusion χ) τ
        Ssym.fib)).obj x.obj))
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (cf : CutFermion S squares) (hcf : cf.obj = orbitLabelCut S fl)
    {X : UnitPalette χ} (hX : G.paletteGrades.Homogeneous X 1)
    (hXn : ((DKs).projection 1).app ((toKaroubi (Opened (centralImage (Ev)) Ssym.fib)).obj
      ((inclusion (centralImage (Ev)) Ssym.fib).obj X)) = 𝟙 _) :
    ∃ (cf' : CutFermion S squares) (_ : cf'.obj = cf.obj)
      (B : FermionBraiding (orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
        S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point) cf'.obj cf'.square) (n : ℕ)
      (v : Fin n → (cf'.obj ⟶ (paletteOrbitCut Kf passageUnitary N S).obj ((paletteInclusion χ).obj X))),
      (∀ l, CentralHom B.toHalfBraiding (readingCutHB Kf passageUnitary N S
        (extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX)) (extras_transparent G hZ T' τ hJ hX)) (v l)) ∧
      ∀ y : cf'.obj ⟶ (paletteOrbitCut Kf passageUnitary N S).obj ((paletteInclusion χ).obj X),
        ∃ w : Fin n → (cf'.obj ⟶ cf'.obj), y = ∑ l, w l ≫ v l := by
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
  have hpas := extras_passage_of_hbIso G hZ T' τ hJ
  have r := neutral_resolution_fermion Ssym hS hf _ hXn
  have hcf' : cf.obj = orbitCompletedCut S ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (Ev)) (centralImage J') (paletteInclusion χ) τ
        Ssym.fib)).obj fl.obj)) :=
    hcf.trans ((orbitLabelCut_eq_completedCut S fl).trans (congrArg (orbitCompletedCut S) (hL fl)))
  exact readingCut_fermionSpan_of_neutralFermion Ssym (paletteInclusion χ) J' τ Kf passageUnitary N S hpas
    (fun X hX => extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX))
    (fun _ hX B => extras_transparent G hZ T' τ hJ hX B)
    (fun hX hX' s U => extrasHB_map G hZ hX hX' s U) (fun hX hX' hXX' U => extrasHB_mul G hZ hX hX' hXX' U)
    (fun B U => (hJ B U).symm) (fun X hX => extras_hbIso_self G hZ X (extras_grade_of_homogeneous G hX))
    hUnit hη squares fl hf (fun X hX U => hbIso_unitary G hZ X (extras_grade_of_homogeneous G hX) U) cf hcf' hX r

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
