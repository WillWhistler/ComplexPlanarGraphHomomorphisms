module

public import SymPlGH.Evaluation.Symmetric.FermionSelection

/-!
# The image of the fermion of the structural opening in the completed projection palette has no points

See Lemma 17.16 and Section 17. Let `Y` be an object of the idempotent completion of the structural
opening, homogeneous of the
neutral grade with self-braiding `-1`, and let the neutral objects of the structural category have half-braidings in
the palette with the extras that are the images of the braiding and transparent to the central image of the even
part. Then the image of `Y` in the completed projection palette has no nonzero arrow from the unit
(`completedImage_pointFree_of_summand`): `Y` is a summand of a neutral object, its image in the opening of the palette
has no nonzero arrow from the unit (`opened_pointFree`), and the completions add none
(`completedProjectionFunctor_pointFree`). In particular the image of a neutral fermion label has no points
(`completedImage_pointFree_of_neutralFermion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.Evaluation.Symmetric

universe w

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)
  (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]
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
local instance fermionPtFreeStrMonoidal : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionPtFreeStrPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeStrLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- The braiding on `O`. -/
local instance fermionPtFreeStrBraided : BraidedCategory (O) :=
  braidedOpenedOfNeutral (J) F T (GradeProjectors.evenCenter_neutral D T) (D.evenCenter_passage T)
/-- The monoidal structure on `Karoubi (O)`. -/
local instance fermionPtFreeKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance fermionPtFreeKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance fermionPtFreeKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The braiding on `Karoubi (O)`. -/
local instance fermionPtFreeKaroubiBraided : BraidedCategory (Karoubi (O)) := IdempotentCompletion.braided
/-- `O` is left rigid: every object has a left dual. -/
local instance fermionPtFreeStrLeftRigid : LeftRigidCategory (O) := openedLeftRigid (J) F
/-- `Karoubi (O)` is left rigid: every object has a left dual. -/
local instance fermionPtFreeKaroubiLeftRigid : LeftRigidCategory (Karoubi (O)) := IdempotentCompletion.leftRigid
/-- The monoidal structure on `OP`. -/
local instance fermionPtFreePalMonoidal : MonoidalCategory (OP) := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance fermionPtFreePalPreadditive : MonoidalPreadditive (OP) := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance fermionPtFreePalLinear : MonoidalLinear ℂ (OP) := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi (OP)`. -/
local instance fermionPtFreePalKaroubiMonoidal : MonoidalCategory (Karoubi (OP)) := IdempotentCompletion.monoidal
/-- `Karoubi (OP)` is a `ℂ`-linear category. -/
local instance fermionPtFreePalKaroubiLinear : Linear ℂ (Karoubi (OP)) := karoubiLinear ℂ

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [Tn : N.TensorContractive]

local notation "DO" => daggerMonoidalOpened Kf passageUnitary
local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N Tn
local notation "M" => completedProjectionNorm N

/-- The monoidal structure on `N.Completed`. -/
local instance fermionPtFreeCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted Tn
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionPtFreeCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance fermionPtFreeNKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance fermionPtFreeNKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance fermionPtFreeNKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeNKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance fermionPtFreeProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- The tensor product on `M` does not increase norms. -/
local instance fermionPtFreeProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive (DO) N
/-- The monoidal structure on `(M).Completed`. -/
local instance fermionPtFreeProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (completedProjectionNorm_tensorContractive (DO) N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance fermionPtFreeProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionPtFreeResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance fermionPtFreeCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance fermionPtFreeOMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance fermionPtFreeOPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeOLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (Oq)`. -/
local instance fermionPtFreeOKaroubiMonoidal : MonoidalCategory (Karoubi (Oq)) := IdempotentCompletion.monoidal
/-- `Karoubi (Oq)` is a `ℂ`-linear category. -/
local instance fermionPtFreeOKaroubiLinear : Linear ℂ (Karoubi (Oq)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (Oq)` is additive in each variable. -/
local instance fermionPtFreeOKaroubiPreadditive : MonoidalPreadditive (Karoubi (Oq)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (Oq)` is `ℂ`-linear in each variable. -/
local instance fermionPtFreeOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (Oq)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance fermionPtFreeCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)



include passage in
/-- **The image of a neutral summand with self-braiding `-1` has no points** in the completed projection palette. -/
theorem completedImage_pointFree_of_summand (Y : Karoubi (O)) (hY : (DK).Homogeneous Y 1)
    (hβ : (β_ Y Y).hom = -𝟙 (Y ⊗ Y))
    (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom)
    (g : 𝟙_ (M).Completed ⟶ (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y)) :
    g = 0 := by
  obtain ⟨X₁, hX₁, p₁₀, hp₁₀, ⟨φ⟩⟩ := exists_neutral_summand D T F Y hY
  let p₁ : (src).obj X₁ ⟶ (src).obj X₁ := p₁₀
  have hp₁ : p₁ ≫ p₁ = p₁ := hp₁₀
  have sign : (p₁ ⊗ₘ p₁) ≫ (β_ ((src).obj X₁) ((src).obj X₁)).hom = -(p₁ ⊗ₘ p₁) :=
    summand_selfBraiding D T F hβ φ
  let Z : OP := (srcP).obj (A.obj X₁)
  let p' : Z ⟶ Z := (H).map p₁
  have hp' : p' ≫ p' = p' := by
    change (H).map p₁ ≫ (H).map p₁ = (H).map p₁
    rw [← CategoryTheory.Functor.map_comp, hp₁]
  have hvan : ∀ u : 𝟙_ (OP) ⟶ Z, u ≫ p' = 0 := fun u =>
    opened_pointFree D T F A J' τ passage Kf passageUnitary N (hb X₁ hX₁) (hold X₁ hX₁) (transparent X₁ hX₁) hp₁
      sign u
  let mF := completedProjectionFunctorMonoidal (DO) N
  have hF := completedProjectionFunctor_pointFree (DO) N p' hp' (N.completed_comp_eq_zero p' hvan)
  let i : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y) ≅
      (completedProjectionFunctor (DO) N).obj ⟨Z, p', hp'⟩ :=
    (completedProjectionFunctor (DO) N).mapIso ((IdempotentCompletion.liftFunctor (H)).mapIso φ)
  rw [← cancel_mono i.hom, Limits.zero_comp,
    ← cancel_epi (Functor.Monoidal.εIso (completedProjectionFunctor (DO) N)).inv, Limits.comp_zero]
  exact hF _

include passage in
/-- **The image of a neutral fermion label has no points** in the completed projection palette Lemma 17.16. -/
theorem completedImage_pointFree_of_neutralFermion
    {Tk : (GradeProjectors.toStructuralGrading (DK)).Balanced}
    (unit : ScalarSimple (𝟙_ (Karoubi (O)))) (fl : InvertibleLabel (Karoubi (O)))
    (hf : (GradeProjectors.toStructuralGrading (DK)).NeutralFermion Tk unit fl)
    (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom)
    (g : 𝟙_ (M).Completed ⟶
      (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)) :
    g = 0 :=
  completedImage_pointFree_of_summand D T F A J' τ passage Kf passageUnitary N fl.obj
    (((GradeProjectors.toStructuralGrading (DK)).labelGrade_eq_iff unit fl).mp hf.grade_one)
    hf.selfBraiding hb hold transparent g

/-- The image functor from the idempotent completion of the structural opening to the completed projection palette
is additive. -/
theorem completedImage_additive :
    (IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N).Additive := by
  have h₁ : (IdempotentCompletion.liftFunctor (H)).Additive := karoubi_lift_additive (H)
  have h₂ : (IdempotentCompletion.liftFunctor N.toCompleted).Additive := karoubi_lift_additive N.toCompleted
  have h₃ : (N.completedProjectionEquivalence).inverse.Additive :=
    CStarNorm.completedProjectionEquivalence_inverseAdditive N
  have hP : (completedProjectionFunctor (DO) N).Additive := by
    change ((IdempotentCompletion.liftFunctor N.toCompleted) ⋙ (N.completedProjectionEquivalence).inverse ⋙
      (M).toCompleted).Additive
    infer_instance
  infer_instance

include passage in
/-- **A resolution by the unit and the fermion label is carried to the completed projection palette** (Lemma 17.16): the
image of an object resolved by copies of the unit and of a label `f` is resolved by copies of the unit and of the
image of `f`. -/
theorem completedImage_resolution {V : Karoubi (O)} {fl : Karoubi (O)}
    (r : FiniteResolution (fun b : Bool => if b then fl else 𝟙_ (Karoubi (O))) V) :
    FiniteResolution (fun b : Bool => if b then
        (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl)
      else 𝟙_ (M).Completed)
      ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj V)) := by
  let mH := mapOpenedMonoidal A (J) J' F τ passage
  let mL := IdempotentCompletion.liftFunctorMonoidal (H)
  let mF := completedProjectionFunctorMonoidal (DO) N
  let Ψ := IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N
  have hΨ : Ψ.Additive := completedImage_additive D T F A J' τ Kf passageUnitary N
  refine (r.map Ψ).of_label_iso id fun b => ?_
  cases b
  · exact (Functor.Monoidal.εIso Ψ).symm
  · exact Iso.refl _

end SymPlGH.CompactOpening
