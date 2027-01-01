module

public import SymPlGH.Evaluation.Symmetric.FermionCutResolution
public import SymPlGH.Evaluation.Symmetric.FermionCutCornerOCCentral

/-!
# Arrows from the fermion at the cut into a neutral sector are spanned by central arrows

See Lemma 17.16 and Section
17. The image at the pointed cut category of an arrow from a neutral summand to a
neutral object, after the normalized comparison of the summand, is central for the half-braiding of the summand along
the normalized comparison and the corner half-braiding of the object (`cutSummand_cut_central`). So the fermion of the
pointed cut category selected from a neutral summand has, on the same object, a fermion with a fermion half-braiding
for its square and a fixed family of central arrows from it to the image of a neutral object resolved by the summand
and the unit, such that every arrow from the image of the summand is a sum of them, each composed after an
endomorphism of the fermion
(`exists_cutFermionBraiding_central`, and its label form `exists_cutFermionBraiding_central_of_label`). The
endomorphisms of the fermion may take different values at different unit points (Section 17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe w

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)
  (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ]
  {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P]
  [MonoidalLinear ℂ P] (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : D.Even T ⥤ Center P) [J'.Braided]
  (τ : centralImage J' ≅ centralImage (D.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (passage : PreservesSectorPassage (K := A) (J := D.evenCenter T) (J' := J') τ)

local notation "J" => GradeProjectors.evenCenter D T
local notation "O" => Opened (centralImage (J)) F
local notation "OP" => Opened (centralImage J') F
local notation "src" => inclusion (centralImage (J)) F
local notation "srcP" => inclusion (centralImage J') F
local notation "H" => mapOpened (centralImage (J)) (centralImage J') A τ F
local notation "DK" => GradeProjectors.karoubi (GradeProjectors.opened (J) F D (GradeProjectors.evenCenter_neutral D T))

attribute [local instance] cutResStrMonoidal
attribute [local instance] cutResStrPreadditive
attribute [local instance] cutResStrLinear
attribute [local instance] cutResStrBraided
attribute [local instance] cutResKaroubiMonoidal
attribute [local instance] cutResKaroubiLinear
attribute [local instance] cutResKaroubiPreadditive
attribute [local instance] cutResKaroubiMonoidalLinear
attribute [local instance] cutResKaroubiBraided
attribute [local instance] cutResStrLeftRigid
attribute [local instance] cutResKaroubiLeftRigid
attribute [local instance] cutResPalMonoidal
attribute [local instance] cutResPalPreadditive
attribute [local instance] cutResPalLinear
attribute [local instance] cutResPalKaroubiMonoidal
attribute [local instance] cutResPalKaroubiLinear

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [Tn : N.TensorContractive]

local notation "DO" => daggerMonoidalOpened Kf passageUnitary
local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N Tn
local notation "M" => completedProjectionNorm N

attribute [local instance] cutResCompletedMonoidal
attribute [local instance] cutResCompletedPreadditive
attribute [local instance] cutResCompletedLinear
attribute [local instance] cutResNKaroubiLinear
attribute [local instance] cutResNKaroubiMonoidal
attribute [local instance] cutResNKaroubiPreadditive
attribute [local instance] cutResNKaroubiMonoidalLinear
attribute [local instance] cutResProjectionMonoidal
attribute [local instance] cutResProjectionTensor
attribute [local instance] cutResProjectionCompletedMonoidal
attribute [local instance] cutResProjectionCompletedPreadditive
attribute [local instance] cutResProjectionCompletedLinear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] cutResResolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] cutResCongruence
attribute [local instance] cutResOMonoidal
attribute [local instance] cutResOPreadditive
attribute [local instance] cutResOLinear
attribute [local instance] cutResOKaroubiMonoidal
attribute [local instance] cutResOKaroubiLinear
attribute [local instance] cutResOKaroubiPreadditive
attribute [local instance] cutResOKaroubiMonoidalLinear
attribute [local instance] cutResCutProjectionMonoidal


attribute [local instance] cutResCutIncl

attribute [local instance] cutResStable

set_option quotPrecheck false in
local notation "Qf" => (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))) ⋙ projectionIncl (Dq)

variable (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
  (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom)
  (hmap : ∀ {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1) (s : X ⟶ X') (U : P),
    (A.map s ▷ U) ≫ ((hb X' hX').β U).hom = ((hb X hX).β U).hom ≫ (U ◁ A.map s))
  (hμ : ∀ {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1) (hXX' : D.Homogeneous (X ⊗ X') 1)
    (U : P), (Functor.LaxMonoidal.μ A X X' ▷ U) ≫ ((hb (X ⊗ X') hXX').β U).hom =
      ((Center.tensorObj ⟨A.obj X, hb X hX⟩ ⟨A.obj X', hb X' hX'⟩).2.β U).hom ≫
        (U ◁ Functor.LaxMonoidal.μ A X X'))
  (hτ : ∀ (B : D.Even T) (U : P), (τ.hom.app B ▷ U) ≫ ((hb B.obj B.property.1).β U).hom =
    (centralPassage J' B U).hom ≫ (U ◁ τ.hom.app B))



variable (hbuP : ∀ X hX U, pD.adjoint ((hb X hX).β U).hom = ((hb X hX).β U).inv)

variable (hbuP : ∀ X hX U, pD.adjoint ((hb X hX).β U).hom = ((hb X hX).β U).inv)

set_option maxHeartbeats 8700000 in
include passage transparent hmap hμ hτ in
/-- **Arrows from the fermion carried along the normalized comparison into a neutral sector are spanned by central
arrows** (Lemma 17.16): for a fermion of the pointed cut category on the image of a neutral summand whose
half-braiding is the half-braiding of the summand along the normalized comparison, carried along an isomorphism,
there is a fixed family of central arrows from the fermion to the image of a neutral object resolved by the summand
and the unit such that every arrow from the image of the summand is a sum of them, each composed after an
endomorphism of the fermion. -/
theorem cutFermion_span_of_summand (hbu : ∀ X hX U, pD.adjoint ((hb X hX).β U).hom = ((hb X hX).β U).inv)
    {X₁ : C} (hX₁ : D.Homogeneous X₁ 1) {p₁ : (src).obj X₁ ⟶ (src).obj X₁} (hp₁ : p₁ ≫ p₁ = p₁)
    (ha : ((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) ≫ (H).map p₁ = (H).map p₁)
    {Y : Karoubi (O)} (φ : Y ≅ ⟨(src).obj X₁, p₁, hp₁⟩) {V : C}
    (r : FiniteResolution (fun b : Bool => if b then Y else 𝟙_ (Karoubi (O))) ((toKaroubi (O)).obj ((src).obj V)))
    (h0 : ∀ g : cutSummandL (DO) N ha ⟶ 𝟙_ (M).Completed, g = 0)
    {h : (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).obj (cutSummandL (DO) N ha) ⟶
      (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).obj (cutSummandL (DO) N ha)}
    (hiso : (h ≫ cutCompO (DO) N S ha) ≫ (Dq).adjoint (h ≫ cutCompO (DO) N S ha) = 𝟙 _)
    (hinv : (cutCompO (DO) N S ha ≫ (Dq).adjoint (cutCompO (DO) N S ha)) ≫ (Dq).adjoint h ≫ h = 𝟙 _)
    {squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g}
    (cf' : CutFermion S squares)
    (hcf' : cf'.obj = (Qf).obj ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y)))
    (ψ' : trivialCorner (Dq) ((CategoryTheory.Quotient.functor (closedOrbitRel (Jo))).obj (cutSummandL (DO) N ha)) ≅
      cf'.obj)
    (B : FermionBraiding (DOC) cf'.obj cf'.square)
    (hB : B.toHalfBraiding = halfBraidingOfIso (cutSummandHalfBraidingC (DO) N S ha
        (openedHalfBraiding_unitary Kf passageUnitary (hb X₁ hX₁) (transparent X₁ hX₁) (hbu X₁ hX₁))
        (mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hX₁ hX₁ p₁) hiso hinv) ψ')
    (hV : D.Homogeneous V 1) :
    ∃ (n : ℕ) (e : Fin n → (cf'.obj ⟶ (Qf).obj ((M).toCompleted.obj (trivialCorner (DC)
        (N.toCompleted.obj ((srcP).obj (A.obj V))))))),
      (∀ i, CentralHom B.toHalfBraiding
        (cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (Jo))
          (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
            (T := completedProjectionNorm_tensorContractive (DO) N)
            (cornerHalfBraiding (DC)
              (N.completedHalfBraiding (openedHalfBraiding J' F (hb V hV) (transparent V hV)))))))
        (e i)) ∧
      ∀ v : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y) ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))),
        ∃ c : Fin n → (cf'.obj ⟶ cf'.obj), eqToHom hcf' ≫ (Qf).map v = ∑ i, c i ≫ e i := by
  have hs0 := cutSummand_span_of_resolution D T F A J' τ passage Kf passageUnitary N (X₁ := X₁)
    (p₁ := p₁) (V := V) (L := Y) hp₁ ha φ r h0
  obtain ⟨n, x, hx, hspan⟩ := hs0
  have hx' : ∀ i, x i = 0 ∨ ∃ γ : (⟨(src).obj X₁, p₁, hp₁⟩ : Karoubi (O)) ⟶ (toKaroubi (O)).obj ((src).obj V),
      x i = (M).toCompleted.map (cutCompK (DO) N ha) ≫ (M).toCompleted.map
        (ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map
          ((H).map γ.f : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj V)))) :
            cutObjectK (DO) N ((srcP).obj (A.obj X₁)) ⟶ cutObjectK (DO) N ((srcP).obj (A.obj V))) := fun i => by
    rcases hx i with h0' | ⟨γ, hγ⟩
    · exact Or.inl h0'
    · have e1 := cutImage_eq_comp D T F A J' τ Kf passageUnitary N (X₁ := X₁) (p₁ := p₁) (V := V) hp₁ ha γ
      exact Or.inr ⟨γ, hγ.trans (e1.trans (Functor.map_comp _ _ _))⟩
  have ht := cutSummandC_span (DO) N S ha
    (openedHalfBraiding_unitary Kf passageUnitary (hb X₁ hX₁) (transparent X₁ hX₁) (hbu X₁ hX₁))
    (mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hX₁ hX₁ p₁) hiso hinv x hspan
    (Γ := (⟨(src).obj X₁, p₁, hp₁⟩ : Karoubi (O)) ⟶ (toKaroubi (O)).obj ((src).obj V))
    (fun γ => ((H).map γ.f : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj V)))
    (fun γ U => mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hX₁ hV γ.f U) hx' ψ'
  obtain ⟨e, he, hse⟩ := ht
  refine ⟨n, e, fun i => ?_, fun v => hse _⟩
  rw [hB]
  exact he i

set_option maxHeartbeats 310000 in
include passage transparent hmap hμ hτ in
/-- **Every arrow from the fermion selected from a neutral summand into a neutral sector is spanned by central
arrows** (Lemma 17.16 and Section 17): in the setting of `nonempty_cutFermionBraiding_of_summand`,
when the image of a neutral object `V` is resolved by copies of the unit and of `Y` and the image of `Y` has no
nonzero arrow to the unit, the object of the fermion is the object of a fermion with a fermion half-braiding for its
square for which every arrow from the image of `Y` to the image of `V`, read at the pointed cut category, is a sum of
arrows central for the corner half-braiding of the image of the opened half-braiding of `V`, each composed after an
endomorphism of the fermion. -/
theorem exists_cutFermionBraiding_central
    (sq : CompletedSquareRoots (M))
    (hTZ : CutTransparentScalars D T F J' Kf passageUnitary N S)
    (Y : Karoubi (O)) (hY : (DK).Homogeneous Y 1) (εY : Y ⊗ Y ≅ 𝟙_ (Karoubi (O)))
    (hβ : (β_ Y Y).hom = -𝟙 (Y ⊗ Y))
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (hbu : ∀ X hX U, pD.adjoint ((hb X hX).β U).hom = ((hb X hX).β U).inv)
    (hUnit : D.Homogeneous (𝟙_ C) 1)
    (hη : ∀ U : P, (Functor.OplaxMonoidal.η A ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A))
    (cf : CutFermion S sq.square)
    (hcf : cf.obj = (Qf).obj ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y)))
    {V : C} (hV : D.Homogeneous V 1)
    (r : FiniteResolution (fun b : Bool => if b then Y else 𝟙_ (Karoubi (O))) ((toKaroubi (O)).obj ((src).obj V)))
    (h0 : ∀ g : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y) ⟶
      𝟙_ (M).Completed, g = 0) :
    ∃ (cf' : CutFermion S sq.square) (hobj : cf'.obj = cf.obj) (B : FermionBraiding (DOC) cf'.obj cf'.square)
      (n : ℕ) (e : Fin n → (cf'.obj ⟶ (Qf).obj ((M).toCompleted.obj (trivialCorner (DC)
        (N.toCompleted.obj ((srcP).obj (A.obj V))))))),
      (∀ i, CentralHom B.toHalfBraiding
        (cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (Jo))
          (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
            (T := completedProjectionNorm_tensorContractive (DO) N)
            (cornerHalfBraiding (DC)
              (N.completedHalfBraiding (openedHalfBraiding J' F (hb V hV) (transparent V hV)))))))
        (e i)) ∧
      ∀ v : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y) ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))),
        ∃ c : Fin n → (cf'.obj ⟶ cf'.obj), eqToHom (hobj.trans hcf) ≫ (Qf).map v = ∑ i, c i ≫ e i := by
  let mH := mapOpenedMonoidal A (J) J' F τ passage
  refine (exists_neutral_summand D T F Y hY).elim fun X₁ hr₁ => ?_
  refine hr₁.elim fun hX₁ hr₂ => ?_
  refine hr₂.elim fun p₁₀ hr₃ => ?_
  refine hr₃.elim fun hp₁₀ hφ => ?_
  refine hφ.elim fun φ => ?_
  let p₁ : (src).obj X₁ ⟶ (src).obj X₁ := p₁₀
  have hp₁ : p₁ ≫ p₁ = p₁ := hp₁₀
  have sign₀ := summand_selfBraiding D T F hβ φ
  let Z : OP := (srcP).obj (A.obj X₁)
  let a : Z ⟶ Z := (H).map p₁
  have ha : a ≫ a = a := by
    change (H).map p₁ ≫ (H).map p₁ = (H).map p₁
    rw [← CategoryTheory.Functor.map_comp, hp₁]
  let mL := IdempotentCompletion.liftFunctorMonoidal (H)
  let Y₁ : Karoubi (O) := ⟨X₁, p₁, hp₁⟩
  let g : Hom (centralImage (J)) F (X₁ ⊗ X₁) (𝟙_ C) := ((φ.inv ⊗ₘ φ.inv) ≫ εY.hom).f
  let εQ : (⟨Z, a, ha⟩ : Karoubi (OP)) ⊗ ⟨Z, a, ha⟩ ≅ 𝟙_ (Karoubi (OP)) :=
    Functor.Monoidal.μIso (IdempotentCompletion.liftFunctor (H)) Y₁ Y₁ ≪≫
      (IdempotentCompletion.liftFunctor (H)).mapIso ((φ.symm ⊗ᵢ φ.symm) ≪≫ εY) ≪≫
        (Functor.Monoidal.εIso (IdempotentCompletion.liftFunctor (H))).symm
  have key : (εQ.hom.f : Z ⊗ Z ⟶ 𝟙_ (OP)) =
      (a ⊗ₘ a) ≫ (srcP).map (Functor.LaxMonoidal.μ A X₁ X₁) ≫ (mapHom A τ g : (srcP).obj (A.obj (X₁ ⊗ X₁)) ⟶ _) ≫
        (srcP).map (Functor.OplaxMonoidal.η A) := by
    have k1 : (Functor.Monoidal.μIso (IdempotentCompletion.liftFunctor (H)) Y₁ Y₁).hom.f =
        (a ⊗ₘ a) ≫ (srcP).map (Functor.LaxMonoidal.μ A X₁ X₁) := rfl
    have k2 : ((IdempotentCompletion.liftFunctor (H)).mapIso ((φ.symm ⊗ᵢ φ.symm) ≪≫ εY)).hom.f =
        (mapHom A τ g : (srcP).obj (A.obj (X₁ ⊗ X₁)) ⟶ _) := rfl
    have k3 : (Functor.Monoidal.εIso (IdempotentCompletion.liftFunctor (H))).symm.hom.f =
        (H).map (𝟙 (𝟙_ (O))) ≫ (srcP).map (Functor.OplaxMonoidal.η A) := rfl
    change ((Functor.Monoidal.μIso (IdempotentCompletion.liftFunctor (H)) Y₁ Y₁).hom ≫
      ((IdempotentCompletion.liftFunctor (H)).mapIso ((φ.symm ⊗ᵢ φ.symm) ≪≫ εY)).hom ≫
        (Functor.Monoidal.εIso (IdempotentCompletion.liftFunctor (H))).symm.hom).f = _
    rw [Karoubi.comp_f, Karoubi.comp_f, k1, k2, k3, CategoryTheory.Functor.map_id, Category.id_comp]
    exact Category.assoc _ _ _
  have hsq := opened_square_centre D T F A J' τ hb transparent hmap hμ hτ hX₁ hUnit hη p₁ g
  have hε : CentreCondition (openedHalfBraiding J' F (hb X₁ hX₁) (transparent X₁ hX₁)) εQ.hom.f :=
    (congrArg (CentreCondition (openedHalfBraiding J' F (hb X₁ hX₁) (transparent X₁ hX₁))) key).mpr hsq
  let ψM : cutSummandL (DO) N ha ≅
      (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y) :=
    (completedProjectionFunctor (DO) N).mapIso ((IdempotentCompletion.liftFunctor (H)).mapIso φ.symm)
  have hbuO := openedHalfBraiding_unitary Kf passageUnitary (hb X₁ hX₁) (transparent X₁ hX₁) (hbu X₁ hX₁)
  have hacO := mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hX₁ hX₁ p₁
  have hself := opened_selfPassage D T F A J' τ passage (hb X₁ hX₁) (hold X₁ hX₁) (transparent X₁ hX₁) sign₀
  have hex := exists_cutFermionBraiding (DO) N S ha hbuO hacO sq.square hTZ hself εQ hε cf hcf ψM
  obtain ⟨hh, hiso, hinv, cf', hobj, ψ, -, B, hB⟩ := hex
  refine ⟨cf', hobj, B, ?_⟩
  have h0L : ∀ g : cutSummandL (DO) N ha ⟶ 𝟙_ (M).Completed, g = 0 := fun g => by
    have e1 : g = ψM.hom ≫ (ψM.inv ≫ g) := by rw [Iso.hom_inv_id_assoc]
    rw [e1, h0 (ψM.inv ≫ g), Limits.comp_zero]
  have hspanV := cutFermion_span_of_summand D T F A J' τ passage Kf passageUnitary N S hb transparent hmap hμ hτ hbu
    (X₁ := X₁) (p₁ := p₁) (Y := Y) (V := V) (h := hh) hX₁ hp₁ ha φ r h0L hiso hinv cf' (hobj.trans hcf) ψ B hB hV
  exact hspanV

include passage transparent hmap hμ hτ in
/-- **Every arrow from the fermion selected from a neutral fermion label into a neutral sector is spanned by central
arrows** (Lemma 17.16): the label form of `exists_cutFermionBraiding_central`. -/
theorem exists_cutFermionBraiding_central_of_label
    (sq : CompletedSquareRoots (M))
    (hTZ : CutTransparentScalars D T F J' Kf passageUnitary N S)
    {Tk : (GradeProjectors.toStructuralGrading (DK)).Balanced}
    (unit : ScalarSimple (𝟙_ (Karoubi (O)))) (fl : InvertibleLabel (Karoubi (O)))
    (hf : (GradeProjectors.toStructuralGrading (DK)).NeutralFermion Tk unit fl)
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (hbu : ∀ X hX U, pD.adjoint ((hb X hX).β U).hom = ((hb X hX).β U).inv)
    (hUnit : D.Homogeneous (𝟙_ C) 1)
    (hη : ∀ U : P, (Functor.OplaxMonoidal.η A ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A))
    (cf : CutFermion S sq.square)
    (hcf : cf.obj = orbitCompletedCut S
      ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)))
    {V : C} (hV : D.Homogeneous V 1)
    (r : FiniteResolution (fun b : Bool => if b then fl.obj else 𝟙_ (Karoubi (O)))
      ((toKaroubi (O)).obj ((src).obj V)))
    (h0 : ∀ g : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj) ⟶
      𝟙_ (M).Completed, g = 0) :
    ∃ (cf' : CutFermion S sq.square) (hobj : cf'.obj = cf.obj) (B : FermionBraiding (DOC) cf'.obj cf'.square)
      (n : ℕ) (e : Fin n → (cf'.obj ⟶ (Qf).obj ((M).toCompleted.obj (trivialCorner (DC)
        (N.toCompleted.obj ((srcP).obj (A.obj V))))))),
      (∀ i, CentralHom B.toHalfBraiding
        (cornerHalfBraiding (Dq) (CategoryTheory.Quotient.quotientHalfBraiding (closedOrbitRel (Jo))
          (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
            (T := completedProjectionNorm_tensorContractive (DO) N)
            (cornerHalfBraiding (DC)
              (N.completedHalfBraiding (openedHalfBraiding J' F (hb V hV) (transparent V hV)))))))
        (e i)) ∧
      ∀ v : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj) ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))),
        ∃ c : Fin n → (cf'.obj ⟶ cf'.obj), eqToHom (hobj.trans hcf) ≫ (Qf).map v = ∑ i, c i ≫ e i := by
  have h := exists_cutFermionBraiding_central D T F A J' τ passage Kf passageUnitary N S hb transparent hmap hμ hτ sq
    hTZ fl.obj (((GradeProjectors.toStructuralGrading (DK)).labelGrade_eq_iff unit fl).mp hf.grade_one)
    (InvertibleLabel.tensorIso fl fl ≪≫ eqToIso (congrArg InvertibleLabel.obj ((pow_two fl).symm.trans hf.square)) ≪≫
      InvertibleLabel.unitIso)
    hf.selfBraiding hold hbu hUnit hη cf
  exact h hcf hV r h0

end SymPlGH.CompactOpening
