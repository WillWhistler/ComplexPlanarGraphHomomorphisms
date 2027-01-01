module

public import SymPlGH.Evaluation.Symmetric.FermionCutResolution
public import SymPlGH.Evaluation.Symmetric.UnitHalfBraidingTransport

/-!
# Points of the image of a neutral sector at the cut are spanned by central points

See Lemma 17.16. Let the image of a neutral object `V` of the structural opening be resolved by copies of
the unit and of an object whose image has no nonzero point. In the completed projection palette every point of the
trivial corner of the image of `V` is a sum of points of a fixed family of central points, for the half-braiding of
the unit and the half-braiding carried from the opened half-braiding of `V`, each composed after an endomorphism of
the unit
(`cutUnit_span_of_resolution`): the summands through the unit are images of arrows between neutral objects, which are
central, and the unit of the second opening carries the half-braiding of the unit (`cutTrivial_unit_central`). The
coefficients are endomorphisms of the unit, which may take different values at different unit points (Section 17);
the criterion is `span_of_resolution_cases`.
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



local notation "I" => IdempotentCompletion.liftFunctor N.toCompleted
local notation "E" => N.completedProjectionEquivalence

/-- A conjugate of a composite through a split object, read through a retraction. -/
theorem conj_split_through {K : Type*} [Category K] {A B B₁ A₁ U : K} (cV : A ≅ B) (c₁ : A₁ ≅ B₁)
    (Fpe : B ⟶ B) (Fp : B ⟶ B₁) (Fe : B₁ ⟶ B) (tη : A₁ ⟶ U) (ti : U ⟶ A₁) (te : A₁ ⟶ A)
    (hF : Fpe = Fp ≫ Fe) (hmid : tη ≫ ti = 𝟙 A₁) (hnat : c₁.hom ≫ Fe ≫ cV.inv = te) :
    cV.hom ≫ Fpe ≫ cV.inv = ((cV.hom ≫ Fp ≫ c₁.inv) ≫ tη) ≫ (ti ≫ te) := by
  subst hF hnat
  simp only [Category.assoc, reassoc_of% hmid, Iso.inv_hom_id_assoc]

/-- The image of an arrow of the second opening between the trivial corners in the completed projection palette. -/
def cutTrivialMap {Z Z' : OP} (g : Z ⟶ Z') :
    (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj Z)) ⟶
      (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj Z')) :=
  (M).toCompleted.map (ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map g)) :
    trivialCorner (DC) (N.toCompleted.obj Z) ⟶ trivialCorner (DC) (N.toCompleted.obj Z'))

/-- The cut map on arrows of the trivial part preserves composites. -/
theorem cutTrivialMap_comp {Z Z' Z'' : OP} (g : Z ⟶ Z') (g' : Z' ⟶ Z'') :
    cutTrivialMap D T F J' Kf passageUnitary N (g ≫ g') =
      cutTrivialMap D T F J' Kf passageUnitary N g ≫ cutTrivialMap D T F J' Kf passageUnitary N g' := by
  unfold cutTrivialMap
  rw [← CategoryTheory.Functor.map_comp]
  congr 1
  apply ObjectProperty.hom_ext
  exact ((congrArg (toKaroubi N.Completed).map (N.toCompleted.map_comp g g')).trans
    ((toKaroubi N.Completed).map_comp _ _))

/-- The cut map on arrows of the trivial part preserves identities. -/
theorem cutTrivialMap_id (Z : OP) :
    cutTrivialMap D T F J' Kf passageUnitary N (𝟙 Z) = 𝟙 _ := by
  unfold cutTrivialMap
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact (M).toCompleted.map_id _

set_option maxHeartbeats 520000 in
/-- **The image of a central arrow between the trivial corners is central.** -/
theorem cutTrivialMap_central {Z Z' : OP} {b : HalfBraiding Z} {b' : HalfBraiding Z'} {g : Z ⟶ Z'}
    (hg : CentralHom b b' g) :
    @CentralHom (M).Completed _ (cutResProjectionCompletedMonoidal D T F J' Kf passageUnitary N) _ _
      (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
        (T := completedProjectionNorm_tensorContractive (DO) N) (cornerHalfBraiding (DC) (N.completedHalfBraiding b)))
      (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
        (T := completedProjectionNorm_tensorContractive (DO) N) (cornerHalfBraiding (DC) (N.completedHalfBraiding b')))
      (cutTrivialMap D T F J' Kf passageUnitary N g) := by
  have h := CStarNorm.completed_central (D := DaggerKaroubi.monoidalDagger (DC)) (M)
    (T := completedProjectionNorm_tensorContractive (DO) N)
    (cornerHalfBraiding_central (DC) _ (N.completed_central hg))
  exact h

/-- **The half-braiding of the unit is carried to the half-braiding of the unit** in the completed projection
palette. -/
theorem cutTrivial_unit_central :
    CentralHom (𝟙_ (Center (M).Completed)).2
      (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
        (T := completedProjectionNorm_tensorContractive (DO) N)
        (cornerHalfBraiding (DC) (N.completedHalfBraiding (𝟙_ (Center (OP))).2)))
      (𝟙 (𝟙_ (M).Completed)) := fun U => by
  have c12 := (cornerHalfBraiding_congr (DC) (CStarNorm.completedHalfBraiding_unit N) U).trans
    (cornerHalfBraiding_unit (DC) U)
  have c3 := CStarNorm.completedHalfBraiding_unit (D := DaggerKaroubi.monoidalDagger (DC)) (M)
    (T := completedProjectionNorm_tensorContractive (DO) N) U
  have e := (congrArg (M).toCompleted.map c12).trans c3
  have e1 : (𝟙 (𝟙_ (M).Completed) ▷ U) = 𝟙 _ := id_whiskerRight _ _
  have e2 : (U ◁ 𝟙 (𝟙_ (M).Completed)) = 𝟙 _ := MonoidalCategory.whiskerLeft_id _ _
  refine (congrArg (· ≫ _) e1).trans ((Category.id_comp _).trans ?_)
  refine e.trans ?_
  exact ((congrArg (_ ≫ ·) e2).trans (Category.comp_id _)).symm

set_option maxHeartbeats 210000 in
/-- **The comparison of the two routes is natural** for the images of arrows between neutral objects. -/
theorem cutComparison_natural {X V : C}
    (g : (toKaroubi (O)).obj ((src).obj X) ⟶ (toKaroubi (O)).obj ((src).obj V)) :
    (cutComparison D T F A J' τ Kf passageUnitary N X).hom ≫
        (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map g ≫
          (cutComparison D T F A J' τ Kf passageUnitary N V).inv =
      cutTrivialMap D T F J' Kf passageUnitary N ((H).map g.f) := by
  let f : trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj X))) ⟶
      trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V))) :=
    ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map ((H).map g.f)))
  have hk : (cutCornerIso D T F A J' τ Kf passageUnitary N X).hom ≫
      (I).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫ (cutCornerIso D T F A J' τ Kf passageUnitary N V).inv =
      (E).functor.map f := by
    apply Karoubi.hom_ext
    change 𝟙 _ ≫ N.toCompleted.map ((H).map g.f) ≫ 𝟙 _ = N.toCompleted.map ((H).map g.f)
    rw [Category.id_comp, Category.comp_id]
  have hk' := congrArg (E).inverse.map hk
  simp only [CategoryTheory.Functor.map_comp] at hk'
  have hn := (E).unitIso.hom.naturality f
  change (M).toCompleted.map ((E).unitIso.hom.app _ ≫
      (E).inverse.map (cutCornerIso D T F A J' τ Kf passageUnitary N X).hom) ≫
      (M).toCompleted.map ((E).inverse.map ((I).map ((IdempotentCompletion.liftFunctor (H)).map g))) ≫
      (M).toCompleted.map ((E).inverse.map (cutCornerIso D T F A J' τ Kf passageUnitary N V).inv ≫
        (E).unitIso.inv.app _) = (M).toCompleted.map f
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 1
  simp only [Category.assoc]
  rw [reassoc_of% hk', ← reassoc_of% hn, Iso.hom_inv_id_app]
  exact Category.comp_id _

set_option maxHeartbeats 820000 in
include passage transparent hmap hμ hτ in
/-- **The points of the image of a neutral object resolved by the unit and a pointless object are spanned by central
points** (Section 17): there is a fixed family of points central for the half-braiding of the unit and the
half-braiding carried to the completed projection palette from the opened half-braiding of the object such that every
point is a sum of them, each composed after an endomorphism of the unit. -/
theorem cutUnit_span_of_resolution (hUnit : D.Homogeneous (𝟙_ C) 1)
    (hη : ∀ U : P, (Functor.OplaxMonoidal.η A ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A))
    {Y : Karoubi (O)} {V : C} (hV : D.Homogeneous V 1)
    (r : FiniteResolution (fun b : Bool => if b then Y else 𝟙_ (Karoubi (O))) ((toKaroubi (O)).obj ((src).obj V)))
    (hpt : ∀ g : 𝟙_ (M).Completed ⟶ (completedProjectionFunctor (DO) N).obj
      ((IdempotentCompletion.liftFunctor (H)).obj Y), g = 0) :
    ∃ (n : ℕ) (e : Fin n → (𝟙_ (M).Completed ⟶
        (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))))),
      (∀ i, CentralHom (𝟙_ (Center (M).Completed)).2
        (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
          (T := completedProjectionNorm_tensorContractive (DO) N)
          (cornerHalfBraiding (DC) (N.completedHalfBraiding (openedHalfBraiding J' F (hb V hV) (transparent V hV)))))
        (e i)) ∧
      ∀ u : 𝟙_ (M).Completed ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))),
        ∃ w : Fin n → (𝟙_ (M).Completed ⟶ 𝟙_ (M).Completed), u = ∑ i, w i ≫ e i := by
  let mH := mapOpenedMonoidal A (J) J' F τ passage
  let ηC : openedCenter J' F (hb (𝟙_ C) hUnit) (transparent (𝟙_ C) hUnit) ⟶ 𝟙_ (Center (OP)) :=
    openedCenterUnitHom J' F _ (Functor.OplaxMonoidal.η A) hη
  have hηiso : IsIso ηC.f := by
    change IsIso ((srcP).map (Functor.OplaxMonoidal.η A))
    infer_instance
  have hηε : ηC.f ≫ (inv ηC).f = 𝟙 _ := by
    rw [← Center.comp_f, IsIso.hom_inv_id, Center.id_f]
  have hεc : CentralHom (𝟙_ (Center (OP))).2 (openedHalfBraiding J' F (hb (𝟙_ C) hUnit) (transparent (𝟙_ C) hUnit))
      (inv ηC).f := (inv ηC).comm
  have hU := cutTrivial_unit_central D T F J' Kf passageUnitary N
  obtain ⟨n, j, p, e, htot⟩ := r
  refine ⟨n, span_of_resolution_cases (CentralHom _ _) CentralHom.zero
    (fun i => (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫
      (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map (p i ≫ e i) ≫
          (cutComparison D T F A J' τ Kf passageUnitary N V).inv)
    (cutComparison_conj_total D T F A J' τ Kf passageUnitary N V (fun i => p i ≫ e i) htot) (fun i => ?_)⟩
  rcases Bool.eq_false_or_eq_true (j i) with hj | hj
  · have hY : (if j i then Y else 𝟙_ (Karoubi (O))) = Y := by simp [hj]
    refine Or.inr ⟨_, (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
        (H) ⋙ completedProjectionFunctor (DO) N).map (p i ≫ eqToHom hY), (IdempotentCompletion.liftFunctor
            (H) ⋙ completedProjectionFunctor (DO) N).map (eqToHom hY.symm ≫ e i) ≫
                (cutComparison D T F A J' τ Kf passageUnitary N V).inv, ?_, hpt⟩
    have hc : (p i ≫ eqToHom hY) ≫ (eqToHom hY.symm ≫ e i) = p i ≫ e i := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h := cutComparison_conj_comp D T F A J' τ Kf passageUnitary N V (p i ≫ eqToHom hY)
      (eqToHom hY.symm ≫ e i)
    exact (congrArg (fun t => (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫
      (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map t ≫
        (cutComparison D T F A J' τ Kf passageUnitary N V).inv) hc.symm).trans h
  · have hY : (if j i then Y else 𝟙_ (Karoubi (O))) = 𝟙_ (Karoubi (O)) := by simp [hj]
    let e' : (toKaroubi (O)).obj ((src).obj (𝟙_ C)) ⟶ (toKaroubi (O)).obj ((src).obj V) := eqToHom hY.symm ≫ e i
    let p' : (toKaroubi (O)).obj ((src).obj V) ⟶ (toKaroubi (O)).obj ((src).obj (𝟙_ C)) := p i ≫ eqToHom hY
    have hnat := cutComparison_natural D T F A J' τ Kf passageUnitary N e'
    refine Or.inl ⟨((cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫
        (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map p' ≫
          (cutComparison D T F A J' τ Kf passageUnitary N (𝟙_ C)).inv) ≫
            cutTrivialMap D T F J' Kf passageUnitary N ηC.f,
      cutTrivialMap D T F J' Kf passageUnitary N (inv ηC).f ≫
        cutTrivialMap D T F J' Kf passageUnitary N ((H).map e'.f), ?_, ?_⟩
    · have hc : p i ≫ e i = p' ≫ e' := by
        simp only [p', e', Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hmid : cutTrivialMap D T F J' Kf passageUnitary N ηC.f ≫
          cutTrivialMap D T F J' Kf passageUnitary N (inv ηC).f = 𝟙 _ := by
        rw [← cutTrivialMap_comp, hηε, cutTrivialMap_id]
      have hF : (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map (p i ≫ e i) =
          (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map p' ≫
            (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map e' := by
        rw [hc, CategoryTheory.Functor.map_comp]
      exact conj_split_through (cutComparison D T F A J' τ Kf passageUnitary N V)
        (cutComparison D T F A J' τ Kf passageUnitary N (𝟙_ C)) _ _ _ _ _ _ hF hmid hnat
    · have h1 := cutTrivialMap_central D T F J' Kf passageUnitary N (b := (𝟙_ (Center (OP))).2)
        (b' := openedHalfBraiding J' F (hb (𝟙_ C) hUnit) (transparent (𝟙_ C) hUnit)) hεc
      have h2 := cutTrivialMap_central D T F J' Kf passageUnitary N
        (b := openedHalfBraiding J' F (hb (𝟙_ C) hUnit) (transparent (𝟙_ C) hUnit))
        (b' := openedHalfBraiding J' F (hb V hV) (transparent V hV))
        (mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hUnit hV e'.f)
      have h := CentralHom.comp (CentralHom.comp hU h1) h2
      have e : (cutTrivialMap D T F J' Kf passageUnitary N (inv ηC).f ≫
          cutTrivialMap D T F J' Kf passageUnitary N ((H).map e'.f) : 𝟙_ (M).Completed ⟶ _) =
            (𝟙 (𝟙_ (M).Completed) ≫ cutTrivialMap D T F J' Kf passageUnitary N (inv ηC).f) ≫
              cutTrivialMap D T F J' Kf passageUnitary N ((H).map e'.f) := by
        rw [Category.id_comp]
      exact (congrArg (CentralHom _ _) e).mpr h

end SymPlGH.CompactOpening
