module

public import SymPlGH.Evaluation.Symmetric.FermionCutSelection
public import SymPlGH.Evaluation.Symmetric.FermionCutSummandTrivial
public import SymPlGH.Evaluation.Symmetric.SelectionGradeSplit
public import SymPlGH.Evaluation.Symmetric.FermionSelectionPointFree

/-!
# Arrows from the cut summand to a neutral sector are spanned by images of arrows of the opening

See Lemma 17.16 and Section
17. Let the image of a neutral object `V` of the structural opening
be resolved, in the idempotent completion of the opening, by copies of the unit and of a summand `⟨X₁, p₁⟩` of a
neutral object. In the completed projection palette every arrow from the image of the summand to the image of `V` is
a sum of images of arrows from the summand to `V`, each composed after an endomorphism of the image of the summand
(`cutSummand_span_of_resolution`, by the criterion `span_of_resolution_cases`): the resolution is carried to the
completed projection palette, the copies of the summand are included by images of arrows of the opening, and the
image of the summand has no nonzero arrow to the unit. The endomorphisms of the image of the summand may take
different values at different unit points (Section 17).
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

/-- The monoidal structure on `O`. -/
local instance cutResStrMonoidal : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance cutResStrPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance cutResStrLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- The braiding on `O`. -/
local instance cutResStrBraided : BraidedCategory (O) :=
  braidedOpenedOfNeutral (J) F T (GradeProjectors.evenCenter_neutral D T) (D.evenCenter_passage T)
/-- The monoidal structure on `Karoubi (O)`. -/
local instance cutResKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance cutResKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance cutResKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance cutResKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The braiding on `Karoubi (O)`. -/
local instance cutResKaroubiBraided : BraidedCategory (Karoubi (O)) := IdempotentCompletion.braided
/-- `O` is left rigid: every object has a left dual. -/
local instance cutResStrLeftRigid : LeftRigidCategory (O) := openedLeftRigid (J) F
/-- `Karoubi (O)` is left rigid: every object has a left dual. -/
local instance cutResKaroubiLeftRigid : LeftRigidCategory (Karoubi (O)) := IdempotentCompletion.leftRigid
/-- The monoidal structure on `OP`. -/
local instance cutResPalMonoidal : MonoidalCategory (OP) := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance cutResPalPreadditive : MonoidalPreadditive (OP) := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance cutResPalLinear : MonoidalLinear ℂ (OP) := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi (OP)`. -/
local instance cutResPalKaroubiMonoidal : MonoidalCategory (Karoubi (OP)) := IdempotentCompletion.monoidal
/-- `Karoubi (OP)` is a `ℂ`-linear category. -/
local instance cutResPalKaroubiLinear : Linear ℂ (Karoubi (OP)) := karoubiLinear ℂ

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [Tn : N.TensorContractive]

local notation "DO" => daggerMonoidalOpened Kf passageUnitary
local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N Tn
local notation "M" => completedProjectionNorm N

/-- The monoidal structure on `N.Completed`. -/
local instance cutResCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted Tn
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance cutResCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance cutResCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance cutResNKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance cutResNKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance cutResNKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance cutResNKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance cutResProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- The tensor product on `M` does not increase norms. -/
local instance cutResProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive (DO) N
/-- The monoidal structure on `(M).Completed`. -/
local instance cutResProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (completedProjectionNorm_tensorContractive (DO) N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance cutResProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance cutResProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance cutResResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance cutResCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance cutResOMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance cutResOPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance cutResOLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (Oq)`. -/
local instance cutResOKaroubiMonoidal : MonoidalCategory (Karoubi (Oq)) := IdempotentCompletion.monoidal
/-- `Karoubi (Oq)` is a `ℂ`-linear category. -/
local instance cutResOKaroubiLinear : Linear ℂ (Karoubi (Oq)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (Oq)` is additive in each variable. -/
local instance cutResOKaroubiPreadditive : MonoidalPreadditive (Karoubi (Oq)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (Oq)` is `ℂ`-linear in each variable. -/
local instance cutResOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (Oq)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance cutResCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)


/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance cutResCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)

/-- The relation `closedOrbitRel (Jo)` is stable under whiskering. -/
local instance cutResStable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (Jo)) :=
  completed_orbit_whisker_stable (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point S.resolves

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

/-- **The resolution criterion for spans**: when the identity of `Y` is a sum of endomorphisms each of which factors
through `X` with an inclusion satisfying `P`, or through an object receiving no nonzero arrow from `X`, there is a
fixed family of arrows `X → Y` satisfying `P` such that every arrow `X → Y` is a sum of them, each composed after an
endomorphism of `X`. -/
theorem span_of_resolution_cases {Q : Type*} [Category Q] [Preadditive Q] {X Y : Q} (P : (X ⟶ Y) → Prop) (hP0 : P 0)
    {n : ℕ} (q : Fin n → (Y ⟶ Y)) (htot : ∑ i, q i = 𝟙 Y)
    (hq : ∀ i, (∃ (pX : Y ⟶ X) (eX : X ⟶ Y), q i = pX ≫ eX ∧ P eX) ∨
      ∃ (W : Q) (pU : Y ⟶ W) (eU : W ⟶ Y), q i = pU ≫ eU ∧ ∀ g : X ⟶ W, g = 0) :
    ∃ e : Fin n → (X ⟶ Y), (∀ i, P (e i)) ∧ ∀ g : X ⟶ Y, ∃ a : Fin n → (X ⟶ X), g = ∑ i, a i ≫ e i := by
  have hi : ∀ i, ∃ (pX : Y ⟶ X) (e : X ⟶ Y), P e ∧ ∀ g : X ⟶ Y, g ≫ q i = (g ≫ pX) ≫ e := fun i => by
    rcases hq i with ⟨pX, eX, he, hc⟩ | ⟨W, pU, eU, he, h0⟩
    · exact ⟨pX, eX, hc, fun g => by rw [he, Category.assoc]⟩
    · refine ⟨0, 0, hP0, fun g => ?_⟩
      rw [he, ← Category.assoc, h0 (g ≫ pU), Limits.zero_comp, Limits.comp_zero]
  choose pX e hP hge using hi
  refine ⟨e, hP, fun g => ⟨fun i => g ≫ pX i, ?_⟩⟩
  calc g = ∑ i, g ≫ q i := by rw [← Preadditive.comp_sum, htot, Category.comp_id]
    _ = ∑ i, (g ≫ pX i) ≫ e i := Finset.sum_congr rfl fun i _ => hge i g

/-- The image of a summand-free arrow vanishes: an object isomorphic to the unit receives no nonzero arrow from an
object without nonzero arrows to the unit. -/
theorem eq_zero_of_iso_unit {Q : Type*} [Category Q] [Preadditive Q] {X W U : Q} (e : W ≅ U)
    (h0 : ∀ g : X ⟶ U, g = 0) (g : X ⟶ W) : g = 0 := by
  have : g = (g ≫ e.hom) ≫ e.inv := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [this, h0 (g ≫ e.hom), Limits.zero_comp]

local notation "I" => IdempotentCompletion.liftFunctor N.toCompleted
local notation "E" => N.completedProjectionEquivalence

/-- The trivial projection corner of the image of a neutral object is the image of its trivial summand. -/
def cutCornerIso (V : C) :
    (E).functor.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))) ≅
      (I).obj ((IdempotentCompletion.liftFunctor (H)).obj ((toKaroubi (O)).obj ((src).obj V))) where
  hom := ⟨𝟙 _, by
    change 𝟙 _ ≫ 𝟙 _ ≫ N.toCompleted.map ((H).map (𝟙 _)) = 𝟙 _
    erw [(H).map_id, N.toCompleted.map_id]
    simp only [Category.comp_id]⟩
  inv := ⟨𝟙 _, by
    change N.toCompleted.map ((H).map (𝟙 _)) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    erw [(H).map_id, N.toCompleted.map_id]
    simp only [Category.comp_id]⟩
  hom_inv_id := Karoubi.hom_ext _ _ (by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.comp_id _)
  inv_hom_id := Karoubi.hom_ext _ _ (by
    change 𝟙 _ ≫ 𝟙 _ = N.toCompleted.map ((H).map (𝟙 _))
    erw [(H).map_id, N.toCompleted.map_id]
    exact Category.comp_id _)

/-- **The comparison of the two routes to the completed projection palette** at a neutral object: the unit of the
projection equivalence followed by the trivial summand. -/
def cutComparison (V : C) :
    (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))) ≅
      (completedProjectionFunctor (DO) N).obj
        ((IdempotentCompletion.liftFunctor (H)).obj ((toKaroubi (O)).obj ((src).obj V))) :=
  (M).toCompleted.mapIso ((E).unitIso.app _ ≪≫ (E).inverse.mapIso (cutCornerIso D T F A J' τ Kf passageUnitary N V))

include passage in
/-- The image of the unit receives no nonzero arrow from an object without nonzero arrows to the unit. -/
theorem cutImage_unit_zero {X : (M).Completed} (h0 : ∀ g : X ⟶ 𝟙_ (M).Completed, g = 0)
    (g : X ⟶ (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj (𝟙_ (Karoubi (O))))) :
    g = 0 := by
  let mH := mapOpenedMonoidal A (J) J' F τ passage
  let mL := IdempotentCompletion.liftFunctorMonoidal (H)
  let mF := completedProjectionFunctorMonoidal (DO) N
  exact eq_zero_of_iso_unit
    (Functor.Monoidal.εIso (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N)).symm h0 g

/-- The comparison conjugate of a composite through an object of the completed opening splits. -/
theorem cutComparison_conj_comp (V : C) {Y : Karoubi (O)} (a : (toKaroubi (O)).obj ((src).obj V) ⟶ Y) (b : Y ⟶
    (toKaroubi (O)).obj ((src).obj V)) :
    (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
        (H) ⋙ completedProjectionFunctor (DO) N).map (a ≫ b) ≫ (cutComparison D T F A J' τ Kf passageUnitary N V).inv =
      ((cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
          (H) ⋙ completedProjectionFunctor (DO) N).map a) ≫ ((IdempotentCompletion.liftFunctor
              (H) ⋙ completedProjectionFunctor (DO) N).map b ≫
                  (cutComparison D T F A J' τ Kf passageUnitary N V).inv) := by
  rw [Functor.map_comp]
  simp only [Category.assoc]

set_option maxHeartbeats 253000 in
/-- The comparison conjugates of a resolution of the identity sum to the identity. -/
theorem cutComparison_conj_total (V : C) {n : ℕ} (q : Fin n → ((toKaroubi (O)).obj ((src).obj V) ⟶ (toKaroubi (O)).obj
    ((src).obj V))) (htot : ∑ i, q i = 𝟙 _) :
    ∑ i, (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
        (H) ⋙ completedProjectionFunctor (DO) N).map (q i) ≫
            (cutComparison D T F A J' τ Kf passageUnitary N V).inv = 𝟙 _ := by
  have hΨ : (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor
      (DO) N).Additive := completedImage_additive D T F A J' τ Kf passageUnitary N
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, htot]
  simp only [CategoryTheory.Functor.map_id]
  exact (congrArg (fun t => (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ t) (Category.id_comp
      (cutComparison D T F A J' τ Kf passageUnitary N V).inv)).trans
    (cutComparison D T F A J' τ Kf passageUnitary N V).hom_inv_id

set_option maxHeartbeats 377000 in
/-- **A summand of the resolution through the cut summand factors through the image of an arrow from the summand.** -/
theorem cutResolution_summand {X₁ : C} {p₁ : (src).obj X₁ ⟶ (src).obj X₁} (hp₁ : p₁ ≫ p₁ = p₁)
    (ha : ((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) ≫ (H).map p₁ = (H).map p₁)
    {V : C} {L : Karoubi (O)} (φ : L ≅ ⟨(src).obj X₁, p₁, hp₁⟩) {Y : Karoubi (O)} (hY : Y = L)
    (pi : (toKaroubi (O)).obj ((src).obj V) ⟶ Y) (ei : Y ⟶ (toKaroubi (O)).obj ((src).obj V)) :
    ∃ (pX : (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))) ⟶ cutSummandL
        (DO) N ha) (g : (⟨(src).obj X₁, p₁, hp₁⟩ : Karoubi (O)) ⟶ (toKaroubi (O)).obj ((src).obj V)),
      (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
          (H) ⋙ completedProjectionFunctor (DO) N).map (pi ≫ ei) ≫
              (cutComparison D T F A J' τ Kf passageUnitary N V).inv = pX ≫
        ((completedProjectionFunctor (DO) N).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫
          (cutComparison D T F A J' τ Kf passageUnitary N V).inv) := by
  refine ⟨(cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
      (H) ⋙ completedProjectionFunctor (DO) N).map (pi ≫ eqToHom hY ≫ φ.hom), φ.inv ≫ eqToHom hY.symm ≫ ei, ?_⟩
  have hc : (pi ≫ eqToHom hY ≫ φ.hom) ≫ (φ.inv ≫ eqToHom hY.symm ≫ ei) = pi ≫ ei := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h := cutComparison_conj_comp D T F A J' τ Kf passageUnitary N V (pi ≫ eqToHom hY ≫ φ.hom)
    (φ.inv ≫ eqToHom hY.symm ≫ ei)
  rw [hc] at h
  exact h

include passage in
/-- **A summand of the resolution through the unit factors through an object without arrows from the cut summand.** -/
theorem cutResolution_unit {X : (M).Completed} (h0 : ∀ g : X ⟶ 𝟙_ (M).Completed, g = 0) {V : C}
    {Y : Karoubi (O)} (hY : Y = 𝟙_ (Karoubi (O))) (pi : (toKaroubi (O)).obj ((src).obj V) ⟶ Y) (ei : Y ⟶ (toKaroubi
        (O)).obj ((src).obj V)) :
    ∃ (W : (M).Completed) (pU : (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj
        (A.obj V)))) ⟶ W) (eU : W ⟶ (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj
            (A.obj V))))),
      (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
          (H) ⋙ completedProjectionFunctor (DO) N).map (pi ≫ ei) ≫
              (cutComparison D T F A J' τ Kf passageUnitary N V).inv = pU ≫ eU ∧ ∀ g : X ⟶ W, g = 0 := by
  refine ⟨_, (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫ (IdempotentCompletion.liftFunctor
      (H) ⋙ completedProjectionFunctor (DO) N).map (pi ≫ eqToHom hY), (IdempotentCompletion.liftFunctor
          (H) ⋙ completedProjectionFunctor (DO) N).map (eqToHom hY.symm ≫ ei) ≫
              (cutComparison D T F A J' τ Kf passageUnitary N V).inv, ?_,
    cutImage_unit_zero D T F A J' τ passage Kf passageUnitary N h0⟩
  have hc : (pi ≫ eqToHom hY) ≫ (eqToHom hY.symm ≫ ei) = pi ≫ ei := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h := cutComparison_conj_comp D T F A J' τ Kf passageUnitary N V (pi ≫ eqToHom hY) (eqToHom hY.symm ≫ ei)
  rw [hc] at h
  exact h

set_option maxHeartbeats 410000 in
/-- **The image of an arrow from a summand to a neutral object is the comparison of the summand followed by the
image of the underlying arrow**, read into the trivial corner of the image of the object. -/
theorem cutImage_eq_comp {X₁ : C} {p₁ : (src).obj X₁ ⟶ (src).obj X₁} (hp₁ : p₁ ≫ p₁ = p₁)
    (ha : ((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) ≫ (H).map p₁ = (H).map p₁)
    {V : C} (g : (⟨(src).obj X₁, p₁, hp₁⟩ : Karoubi (O)) ⟶ (toKaroubi (O)).obj ((src).obj V)) :
    (completedProjectionFunctor (DO) N).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫
        (cutComparison D T F A J' τ Kf passageUnitary N V).inv =
      (M).toCompleted.map (isometryHom (DC) (summandComp (DO) N ha) (summandComp_p (DO) N ha) ≫
        (ObjectProperty.homMk ((toKaroubi N.Completed).map (N.toCompleted.map
          ((H).map g.f : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj V)))) :
          trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj X₁))) ⟶
            trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V))))) := by
  let x : (I).obj ⟨(srcP).obj (A.obj X₁), (H).map p₁, ha⟩ ⟶
      (E).functor.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))) :=
    (I).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫ (cutCornerIso D T F A J' τ Kf passageUnitary N V).inv
  have eκ : (completedProjectionFunctor (DO) N).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫
      (cutComparison D T F A J' τ Kf passageUnitary N V).inv =
      (M).toCompleted.map ((E).inverse.map x ≫
        (E).unitIso.inv.app (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V))))) := by
    change (M).toCompleted.map _ ≫ (M).toCompleted.map ((E).inverse.map
      (cutCornerIso D T F A J' τ Kf passageUnitary N V).inv ≫ (E).unitIso.inv.app _) = _
    rw [← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
    rfl
  rw [eκ]
  refine congrArg (M).toCompleted.map
    ((summandCorner_trivial_eq (DO) N ha (one_ne_zero : (1 : ℂ) ≠ 0) _ x).trans ?_)
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change ((1 : ℂ) • summandComp (DO) N ha) ≫ ((1 : ℂ)⁻¹ • (x.f : N.toCompleted.obj ((srcP).obj (A.obj X₁)) ⟶ _)) =
    summandComp (DO) N ha ≫ N.toCompleted.map ((H).map g.f : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj V))
  rw [one_smul, inv_one, one_smul]
  change summandComp (DO) N ha ≫ (N.toCompleted.map ((H).map g.f : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj V)) ≫
    𝟙 _) = _
  rw [Category.comp_id]

set_option maxHeartbeats 372000 in
include passage in
/-- **The arrows from the cut summand to the image of a neutral object resolved by the summand and the unit are
spanned by images of arrows from the summand** (Lemma 17.16 and Section 17): there is a fixed family of arrows,
each zero or the image of an arrow from the summand to the neutral object read into the trivial corner of the image
of the object, such that every arrow is a sum of them, each composed after an endomorphism of the cut summand. -/
theorem cutSummand_span_of_resolution {X₁ : C} {p₁ : (src).obj X₁ ⟶ (src).obj X₁} (hp₁ : p₁ ≫ p₁ = p₁)
    (ha : ((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) ≫ (H).map p₁ = (H).map p₁)
    {V : C} {L : Karoubi (O)} (φ : L ≅ ⟨(src).obj X₁, p₁, hp₁⟩)
    (r : FiniteResolution (fun b : Bool => if b then L else 𝟙_ (Karoubi (O))) ((toKaroubi (O)).obj ((src).obj V)))
    (h0 : ∀ g : cutSummandL (DO) N ha ⟶ 𝟙_ (M).Completed, g = 0) :
    ∃ (n : ℕ) (x : Fin n → (cutSummandL (DO) N ha ⟶
        (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))))),
      (∀ i, x i = 0 ∨
        ∃ g : (⟨(src).obj X₁, p₁, hp₁⟩ : Karoubi (O)) ⟶ (toKaroubi (O)).obj ((src).obj V),
          x i = (completedProjectionFunctor (DO) N).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫
            (cutComparison D T F A J' τ Kf passageUnitary N V).inv) ∧
      ∀ w : cutSummandL (DO) N ha ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))),
        ∃ c : Fin n → (cutSummandL (DO) N ha ⟶ cutSummandL (DO) N ha), w = ∑ i, c i ≫ x i := by
  obtain ⟨n, j, p, e, htot⟩ := r
  let Pi : (cutSummandL (DO) N ha ⟶
      (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V))))) → Prop := fun x =>
    x = 0 ∨ ∃ g : (⟨(src).obj X₁, p₁, hp₁⟩ : Karoubi (O)) ⟶ (toKaroubi (O)).obj ((src).obj V),
      x = (completedProjectionFunctor (DO) N).map ((IdempotentCompletion.liftFunctor (H)).map g) ≫
        (cutComparison D T F A J' τ Kf passageUnitary N V).inv
  let q : Fin n → ((M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))) ⟶
      (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V))))) := fun i =>
    (cutComparison D T F A J' τ Kf passageUnitary N V).hom ≫
      (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).map (p i ≫ e i) ≫
        (cutComparison D T F A J' τ Kf passageUnitary N V).inv
  have htq : ∑ i, q i = 𝟙 _ := cutComparison_conj_total D T F A J' τ Kf passageUnitary N V (fun i => p i ≫ e i) htot
  have hq : ∀ i, (∃ (pX : (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))) ⟶
      cutSummandL (DO) N ha) (eX : cutSummandL (DO) N ha ⟶
        (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V))))), q i = pX ≫ eX ∧ Pi eX) ∨
      ∃ (W : (M).Completed) (pU : (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj
        (A.obj V)))) ⟶ W) (eU : W ⟶ (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj
          (A.obj V))))), q i = pU ≫ eU ∧ ∀ g : cutSummandL (DO) N ha ⟶ W, g = 0 := fun i => by
    rcases Bool.eq_false_or_eq_true (j i) with hj | hj
    · have hs := cutResolution_summand D T F A J' τ Kf passageUnitary N hp₁ ha φ (by simp [hj]) (p i) (e i)
      obtain ⟨pX, g, hqi⟩ := hs
      exact Or.inl ⟨pX, _, hqi, Or.inr ⟨g, rfl⟩⟩
    · have hu := cutResolution_unit D T F A J' τ passage Kf passageUnitary N h0 (by simp [hj]) (p i) (e i)
      exact Or.inr hu
  have hspan := span_of_resolution_cases Pi (Or.inl rfl) q htq hq
  exact ⟨n, hspan⟩

end SymPlGH.CompactOpening
