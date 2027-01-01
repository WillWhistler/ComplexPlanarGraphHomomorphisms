module

public import SymPlGH.Evaluation.Symmetric.FermionSelection
public import SymPlGH.Evaluation.Symmetric.FermionAssemblyObj

/-!
# The fermion of the structural opening at the pointed cut category, exhibited

See Lemma 17.16 and Section 17. The fermion of the
pointed cut category built from a fermion `Y` of the completed second opening (`nonempty_cutFermion_of_summand`) is the
image of `Y` along the comparison of the openings and the completed projections, carried to the pointed cut category,
and the left and right actions of the unit endomorphisms agree on its image in the orbit quotient
(`exists_cutFermion_of_summand_obj`), in particular for a neutral fermion label
(`exists_cutFermion_of_neutralFermion_obj`).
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

attribute [local instance] fermionSelStrMonoidal
attribute [local instance] fermionSelStrPreadditive
attribute [local instance] fermionSelStrLinear
attribute [local instance] fermionSelStrBraided
attribute [local instance] fermionSelKaroubiMonoidal
attribute [local instance] fermionSelKaroubiLinear
attribute [local instance] fermionSelKaroubiPreadditive
attribute [local instance] fermionSelKaroubiMonoidalLinear
attribute [local instance] fermionSelKaroubiBraided
attribute [local instance] fermionSelStrLeftRigid
attribute [local instance] fermionSelKaroubiLeftRigid
attribute [local instance] fermionSelPalMonoidal
attribute [local instance] fermionSelPalPreadditive
attribute [local instance] fermionSelPalLinear
attribute [local instance] fermionSelPalKaroubiMonoidal
attribute [local instance] fermionSelPalKaroubiLinear

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [Tn : N.TensorContractive]

local notation "DO" => daggerMonoidalOpened Kf passageUnitary
local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N Tn
local notation "M" => completedProjectionNorm N

attribute [local instance] fermionSelCompletedMonoidal
attribute [local instance] fermionSelCompletedPreadditive
attribute [local instance] fermionSelCompletedLinear
attribute [local instance] fermionSelNKaroubiLinear
attribute [local instance] fermionSelNKaroubiMonoidal
attribute [local instance] fermionSelNKaroubiPreadditive
attribute [local instance] fermionSelNKaroubiMonoidalLinear
attribute [local instance] fermionSelProjectionMonoidal
attribute [local instance] fermionSelProjectionTensor
attribute [local instance] fermionSelProjectionCompletedMonoidal
attribute [local instance] fermionSelProjectionCompletedPreadditive
attribute [local instance] fermionSelProjectionCompletedLinear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] fermionSelResolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

attribute [local instance] fermionSelCongruence
attribute [local instance] fermionSelOMonoidal
attribute [local instance] fermionSelOPreadditive
attribute [local instance] fermionSelOLinear
attribute [local instance] fermionSelOKaroubiMonoidal
attribute [local instance] fermionSelOKaroubiLinear
attribute [local instance] fermionSelOKaroubiPreadditive
attribute [local instance] fermionSelOKaroubiMonoidalLinear
attribute [local instance] fermionSelCutProjectionMonoidal


set_option maxHeartbeats 400000 in
include passage in
/-- **The fermion at the pointed cut category from a fermion of the structural opening, exhibited** (Lemma 17.16 and
Section 17): the image of the fermion in the pointed cut category, with agreeing left and right actions of the unit
endomorphisms on its image in the orbit quotient. -/
theorem exists_cutFermion_of_summand_obj
    (sq : CompletedSquareRoots (M))
    (Y : Karoubi (O))
    (hY : (DK).Homogeneous Y 1)
    (εY : Y ⊗ Y ≅ 𝟙_ (Karoubi (O))) (hβ : (β_ Y Y).hom = -𝟙 (Y ⊗ Y))
    (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom) :
    ∃ cf : CutFermion S sq.square,
      cf.obj = orbitCompletedCut S ((completedProjectionFunctor (DO) N).obj
        ((IdempotentCompletion.liftFunctor (H)).obj Y)) ∧
        OrbitUnitCentral S ((completedProjectionFunctor (DO) N).obj
          ((IdempotentCompletion.liftFunctor (H)).obj Y)) := by
  let mH := mapOpenedMonoidal A (J) J' F τ passage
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
  have hI1 : ∀ e : 𝟙_ (OP) ⟶ 𝟙_ (OP), leftUnitEnd Z e = rightUnitEnd Z e := fun e =>
    opened_unitEnd D T F A J' (hb X₁ hX₁) (transparent X₁ hX₁) e
  let mL := IdempotentCompletion.liftFunctorMonoidal (H)
  let mF := completedProjectionFunctorMonoidal (DO) N
  let Ψ := IdempotentCompletion.liftFunctor (H) ⋙ completedProjectionFunctor (DO) N
  have hκ := squareContracts_of_braiding hβ εY
  exact Exists.elim (exists_cutFermion_obj (DO) N S sq.square p' hp' hvan hI1
    ((completedProjectionFunctor (DO) N).mapIso ((IdempotentCompletion.liftFunctor (H)).mapIso φ))
    (Functor.Monoidal.μIso Ψ Y Y ≪≫ Ψ.mapIso εY ≪≫ (Functor.Monoidal.εIso Ψ).symm)
    (squareContracts_map Ψ εY hκ)) fun f hf => Exists.elim hf fun ε h =>
      ⟨⟨f, ε, h.1, h.2.1, h.2.2.1⟩, h.2.2.2.1, h.2.2.2.2⟩

include passage in
/-- **The fermion at the pointed cut category from a neutral fermion label of the structural opening, exhibited**
(Lemma 17.16): the image of the label, with agreeing left and right actions of the unit endomorphisms on its
image in the orbit quotient. -/
theorem exists_cutFermion_of_neutralFermion_obj
    (sq : CompletedSquareRoots (M))
    {Tk : (GradeProjectors.toStructuralGrading (DK)).Balanced}
    (unit : ScalarSimple (𝟙_ (Karoubi (O)))) (fl : InvertibleLabel (Karoubi (O)))
    (hf : (GradeProjectors.toStructuralGrading (DK)).NeutralFermion Tk unit fl)
    (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom) :
    ∃ cf : CutFermion S sq.square,
      cf.obj = orbitCompletedCut S ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj
        fl.obj)) ∧
        OrbitUnitCentral S ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj
          fl.obj)) :=
  exists_cutFermion_of_summand_obj D T F A J' τ passage Kf passageUnitary N S sq fl.obj
    (((GradeProjectors.toStructuralGrading (DK)).labelGrade_eq_iff unit fl).mp hf.grade_one)
    (InvertibleLabel.tensorIso fl fl ≪≫ eqToIso (congrArg InvertibleLabel.obj ((pow_two fl).symm.trans hf.square)) ≪≫
      InvertibleLabel.unitIso)
    hf.selfBraiding hb hold transparent

end SymPlGH.CompactOpening
