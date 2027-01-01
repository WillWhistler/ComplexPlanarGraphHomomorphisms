module

public import SymPlGH.Evaluation.Symmetric.OpenedExtrasCentral
public import SymPlGH.Evaluation.Symmetric.OpenedCenterSource
public import SymPlGH.Evaluation.Symmetric.FermionCutConj
public import SymPlGH.Evaluation.Symmetric.FermionSelection
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift
public import SymPlGH.Evaluation.Symmetric.FermionSelectionObj
public import SymPlGH.Evaluation.Symmetric.CutFermionBraided

/-!
# The fermion half-braiding at the fermion selected from the structural opening

See Lemma 17.16 and Section 17. In the second
opening, the opened square of a summand of the structural opening satisfies the centre condition for the opened
half-braiding (`opened_square_centre`): it is the composite of four morphisms of the centre of the second opening,
the image of the idempotent, the tensor comparison of `A`, the image of the structural square and the unit comparison.
So a fermion of the pointed cut category that is the image of a homogeneous summand `Y` of the structural opening with a
square and self-braiding `-1` has, on the same object, a fermion with a fermion half-braiding for its square
(`nonempty_cutFermionBraiding_of_summand`):
`Y` is a summand `⟨X₁, p₁⟩` of a neutral object, `p₁` maps to a central idempotent with self-passage `-1`, and the
square of `Y` maps to a square with the centre condition. For the image of a neutral fermion label the summand is the
label itself (`nonempty_cutFermionBraiding_of_label`).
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
local instance fermionBrSelStrMonoidal : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionBrSelStrPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionBrSelStrLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- The braiding on `O`. -/
local instance fermionBrSelStrBraided : BraidedCategory (O) :=
  braidedOpenedOfNeutral (J) F T (GradeProjectors.evenCenter_neutral D T) (D.evenCenter_passage T)
/-- The monoidal structure on `Karoubi (O)`. -/
local instance fermionBrSelKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- `Karoubi (O)` is a `ℂ`-linear category. -/
local instance fermionBrSelKaroubiLinear : Linear ℂ (Karoubi (O)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (O)` is additive in each variable. -/
local instance fermionBrSelKaroubiPreadditive : MonoidalPreadditive (Karoubi (O)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (O)` is `ℂ`-linear in each variable. -/
local instance fermionBrSelKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (O)) := karoubi_monoidal_linear
/-- The braiding on `Karoubi (O)`. -/
local instance fermionBrSelKaroubiBraided : BraidedCategory (Karoubi (O)) := IdempotentCompletion.braided
/-- `O` is left rigid: every object has a left dual. -/
local instance fermionBrSelStrLeftRigid : LeftRigidCategory (O) := openedLeftRigid (J) F
/-- `Karoubi (O)` is left rigid: every object has a left dual. -/
local instance fermionBrSelKaroubiLeftRigid : LeftRigidCategory (Karoubi (O)) := IdempotentCompletion.leftRigid
/-- The monoidal structure on `OP`. -/
local instance fermionBrSelPalMonoidal : MonoidalCategory (OP) := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance fermionBrSelPalPreadditive : MonoidalPreadditive (OP) := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance fermionBrSelPalLinear : MonoidalLinear ℂ (OP) := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi (OP)`. -/
local instance fermionBrSelPalKaroubiMonoidal : MonoidalCategory (Karoubi (OP)) := IdempotentCompletion.monoidal
/-- `Karoubi (OP)` is a `ℂ`-linear category. -/
local instance fermionBrSelPalKaroubiLinear : Linear ℂ (Karoubi (OP)) := karoubiLinear ℂ

variable {dE : MonoidalDagger (D.evenProperty T).FullSubcategory} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') F)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [Tn : N.TensorContractive]

local notation "DO" => daggerMonoidalOpened Kf passageUnitary
local notation "DC" => CStarNorm.monoidalDaggerCompleted (DO) N Tn
local notation "M" => completedProjectionNorm N

/-- The monoidal structure on `N.Completed`. -/
local instance fermionBrSelCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted Tn
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fermionBrSelCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionBrSelCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance fermionBrSelNKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance fermionBrSelNKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance fermionBrSelNKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance fermionBrSelNKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance fermionBrSelProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (DC)
/-- The tensor product on `M` does not increase norms. -/
local instance fermionBrSelProjectionTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive (DO) N
/-- The monoidal structure on `(M).Completed`. -/
local instance fermionBrSelProjectionCompletedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (completedProjectionNorm_tensorContractive (DO) N)
/-- The tensor product on `(M).Completed` is additive in each variable. -/
local instance fermionBrSelProjectionCompletedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
/-- The tensor product on `(M).Completed` is `ℂ`-linear in each variable. -/
local instance fermionBrSelProjectionCompletedLinear : MonoidalLinear ℂ (M).Completed :=
  (M).monoidal_completed_linear

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The identity of every object of the completion of `M` splits as a finite sum through the labels
    `S.labels.obj`. -/
local instance fermionBrSelResolves : HasFiniteLabelResolutions (M) S.labels.obj := S.resolves

local notation "Jo" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Oq" => CategoryTheory.Quotient (closedOrbitRel (Jo))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

/-- `closedOrbitRel (Jo)` is a congruence on morphisms. -/
local instance fermionBrSelCongruence : Congruence (closedOrbitRel (Jo)) :=
  completedOrbitCongruence (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Oq`. -/
local instance fermionBrSelOMonoidal : MonoidalCategory (Oq) :=
  completedOrbitMonoidal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is additive in each variable. -/
local instance fermionBrSelOPreadditive : MonoidalPreadditive (Oq) :=
  completed_orbit_monoidal_preadditive (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The tensor product on `Oq` is `ℂ`-linear in each variable. -/
local instance fermionBrSelOLinear : MonoidalLinear ℂ (Oq) :=
  completed_orbit_monoidal_linear (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
    S.labels.unitIso S.labels.tensorIso S.point
/-- The monoidal structure on `Karoubi (Oq)`. -/
local instance fermionBrSelOKaroubiMonoidal : MonoidalCategory (Karoubi (Oq)) := IdempotentCompletion.monoidal
/-- `Karoubi (Oq)` is a `ℂ`-linear category. -/
local instance fermionBrSelOKaroubiLinear : Linear ℂ (Karoubi (Oq)) := karoubiLinear ℂ
/-- The tensor product on `Karoubi (Oq)` is additive in each variable. -/
local instance fermionBrSelOKaroubiPreadditive : MonoidalPreadditive (Karoubi (Oq)) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi (Oq)` is `ℂ`-linear in each variable. -/
local instance fermionBrSelOKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi (Oq)) := karoubi_monoidal_linear
/-- The property `projectionProperty (Dq).toComplexDagger` contains the unit and is closed under
    the tensor product. -/
local instance fermionBrSelCutProjectionMonoidal : (projectionProperty (Dq).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Dq)


/-- `projectionIncl (Dq)` is a monoidal functor. -/
local instance fermionBrSelCutIncl : (projectionIncl (Dq)).Monoidal := projectionInclMonoidal (Dq)

set_option quotPrecheck false in
local notation "Qf" => (CategoryTheory.Quotient.functor (closedOrbitRel (Jo))) ⋙ projectionIncl (Dq)

/-- **The transparent scalars of the pointed cut category are scalars** (Lemma 17.16: `End_(Z(C_2))(1) = k`): every
endomorphism of the unit acting in the same way on both sides of every object is a multiple of the identity. -/
def CutTransparentScalars : Prop :=
  ∀ t : 𝟙_ (OC) ⟶ 𝟙_ (OC), (∀ X : OC, (λ_ X).inv ≫ (t ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ t) ≫ (ρ_ X).hom) →
    ∃ c : ℂ, t = c • 𝟙 _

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

include hmap hμ hτ in
/-- **The opened square of a summand of the structural opening satisfies the centre condition** (Lemma 17.16 and
Section 17): for an arrow `g: X₁ ⊗ X₁ → 1` of the first opening between neutral objects and an idempotent `p` of `X₁`,
the composite `(p' ⊗ p') ≫ μ_A ≫ H(g) ≫ η_A` in the second opening, `p'` the image of `p`, satisfies the centre
condition for the opened half-braiding of `A(X₁)`. -/
theorem opened_square_centre {X₁ : C} (hX₁ : D.Homogeneous X₁ 1) (hUnit : D.Homogeneous (𝟙_ C) 1)
    (hη : ∀ U : P, (Functor.OplaxMonoidal.η A ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A))
    (p₁ : (src).obj X₁ ⟶ (src).obj X₁) (g : Hom (centralImage (J)) F (X₁ ⊗ X₁) (𝟙_ C)) :
    CentreCondition (openedHalfBraiding J' F (hb X₁ hX₁) (transparent X₁ hX₁))
      ((((H).map p₁ : (srcP).obj (A.obj X₁) ⟶ (srcP).obj (A.obj X₁)) ⊗ₘ (H).map p₁) ≫
        (srcP).map (Functor.LaxMonoidal.μ A X₁ X₁) ≫ (mapHom A τ g : (srcP).obj (A.obj (X₁ ⊗ X₁)) ⟶ _) ≫
        (srcP).map (Functor.OplaxMonoidal.η A)) := by
  have hXX := D.tensor_homogeneous hX₁ hX₁
  rw [mul_one] at hXX
  let oX := openedCenter J' F (hb X₁ hX₁) (transparent X₁ hX₁)
  let aC : oX ⟶ oX := ⟨(H).map p₁, mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hX₁ hX₁ p₁⟩
  let μC : oX ⊗ oX ⟶ openedCenter J' F (hb (X₁ ⊗ X₁) hXX) (transparent (X₁ ⊗ X₁) hXX) :=
    openedCenterTensorHom J' F _ _ _ (Functor.LaxMonoidal.μ A X₁ X₁) (hμ hX₁ hX₁ hXX)
  let gC : openedCenter J' F (hb (X₁ ⊗ X₁) hXX) (transparent (X₁ ⊗ X₁) hXX) ⟶
      openedCenter J' F (hb (𝟙_ C) hUnit) (transparent (𝟙_ C) hUnit) :=
    ⟨mapHom A τ g, mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hXX hUnit g⟩
  let ηC : openedCenter J' F (hb (𝟙_ C) hUnit) (transparent (𝟙_ C) hUnit) ⟶ 𝟙_ (Center (OP)) :=
    openedCenterUnitHom J' F _ (Functor.OplaxMonoidal.η A) hη
  exact centreCondition_of_hom _ ((aC ⊗ₘ aC) ≫ μC ≫ gC ≫ ηC)

set_option maxHeartbeats 4600000 in
include passage transparent hmap hμ hτ in
/-- **The fermion half-braiding at the fermion of the pointed cut category selected from a neutral summand**
(Lemma 17.16 and Section 17): when the fermion `cf` of the pointed cut category is the image of a homogeneous
object `Y` of the idempotent completion of the structural opening with a square and self-braiding `-1`, and the
neutral objects carry unitary transparent half-braidings in the palette for which the images of the neutral arrows,
the tensor and unit comparisons of `A` and the comparison `τ` are central, the object of `cf` is the object of a
fermion `cf'` carrying a fermion half-braiding for its square. -/
theorem nonempty_cutFermionBraiding_of_summand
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
    (hcf : cf.obj = (Qf).obj ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y))) :
    ∃ cf' : CutFermion S sq.square, cf'.obj = cf.obj ∧ Nonempty (FermionBraiding (DOC) cf'.obj cf'.square) := by
  let mH := mapOpenedMonoidal A (J) J' F τ passage
  obtain ⟨X₁, hX₁, p₁₀, hp₁₀, ⟨φ⟩⟩ := exists_neutral_summand D T F Y hY
  let p₁ : (src).obj X₁ ⟶ (src).obj X₁ := p₁₀
  have hp₁ : p₁ ≫ p₁ = p₁ := hp₁₀
  have sign₀ : (p₁ ⊗ₘ p₁) ≫ (β_ ((src).obj X₁) ((src).obj X₁)).hom = -(p₁ ⊗ₘ p₁) :=
    summand_selfBraiding D T F hβ φ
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
  have hε : CentreCondition (openedHalfBraiding J' F (hb X₁ hX₁) (transparent X₁ hX₁)) εQ.hom.f :=
    (congrArg (CentreCondition (openedHalfBraiding J' F (hb X₁ hX₁) (transparent X₁ hX₁))) key).mpr
      (opened_square_centre D T F A J' τ hb transparent hmap hμ hτ hX₁ hUnit hη p₁ g)
  let ψM : cutSummandL (DO) N ha ≅
      (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj Y) :=
    (completedProjectionFunctor (DO) N).mapIso ((IdempotentCompletion.liftFunctor (H)).mapIso φ.symm)
  exact nonempty_cutFermionBraiding (DO) N S ha
    (openedHalfBraiding_unitary Kf passageUnitary (hb X₁ hX₁) (transparent X₁ hX₁) (hbu X₁ hX₁))
    (mapHom_openedCentral D T F A J' τ hb transparent hmap hμ hτ hX₁ hX₁ p₁)
    sq.square hTZ
    (opened_selfPassage D T F A J' τ passage (hb X₁ hX₁) (hold X₁ hX₁) (transparent X₁ hX₁) sign₀)
    εQ hε cf hcf ψM

include passage transparent hmap hμ hτ in
/-- **The fermion half-braiding at the fermion of the pointed cut category selected from a neutral fermion label**
(Lemma 17.16 and Section 17): when the fermion `cf` of the pointed cut category is the image of a neutral
fermion label of the idempotent completion of the structural opening, and the neutral objects carry unitary
transparent half-braidings in the palette as in `nonempty_cutFermionBraiding_of_summand`, the object of `cf` is the
object of a fermion `cf'` carrying a fermion half-braiding for its square. -/
theorem nonempty_cutFermionBraiding_of_label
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
      ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj))) :
    ∃ cf' : CutFermion S sq.square, cf'.obj = cf.obj ∧ Nonempty (FermionBraiding (DOC) cf'.obj cf'.square) :=
  nonempty_cutFermionBraiding_of_summand D T F A J' τ passage Kf passageUnitary N S hb transparent hmap hμ hτ sq hTZ
    fl.obj
    (((GradeProjectors.toStructuralGrading (DK)).labelGrade_eq_iff unit fl).mp hf.grade_one)
    (InvertibleLabel.tensorIso fl fl ≪≫ eqToIso (congrArg InvertibleLabel.obj ((pow_two fl).symm.trans hf.square)) ≪≫
      InvertibleLabel.unitIso)
    hf.selfBraiding hold hbu hUnit hη cf hcf

/-- **The inverse of a central isomorphism is central.** -/
theorem central_inv {Q : Type*} [Category Q] [MonoidalCategory Q] {X Y : Q} (e : X ≅ Y)
    {bX : ∀ U : Q, X ⊗ U ≅ U ⊗ X} {bY : ∀ U : Q, Y ⊗ U ≅ U ⊗ Y}
    (h : ∀ U, (e.hom ▷ U) ≫ (bY U).hom = (bX U).hom ≫ (U ◁ e.hom)) (U : Q) :
    (e.inv ▷ U) ≫ (bX U).hom = (bY U).hom ≫ (U ◁ e.inv) := by
  have h' := h U
  rw [← cancel_epi (e.hom ▷ U), ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp,
    reassoc_of% h', ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

include passage transparent hmap hμ hτ in
/-- **The braided fermion of the pointed cut category selected from a neutral fermion label** (Lemma 17.16 and
Section 17): the image at the cut of a neutral fermion label of the idempotent completion of the structural opening
is a fermion of the pointed cut category on which the left and right actions of the unit endomorphisms agree, and it
carries a fermion half-braiding for its square. -/
theorem exists_braidedCutFermion_of_label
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
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A)) :
    ∃ cf : CutFermion S sq.square,
      cf.obj = orbitCompletedCut S
        ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)) ∧
      OrbitUnitCentral S ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)) ∧
      Nonempty (FermionBraiding (DOC) cf.obj cf.square) := by
  have hcf := exists_cutFermion_of_neutralFermion_obj D T F A J' τ passage Kf passageUnitary N S sq unit fl hf
    hb hold transparent
  obtain ⟨cf, h1, h2⟩ := hcf
  have hB := nonempty_cutFermionBraiding_of_label D T F A J' τ passage Kf passageUnitary N S hb transparent
    hmap hμ hτ sq hTZ unit fl hf hold hbu hUnit hη cf
  have hB₂ := hB h1
  obtain ⟨cf', hobj, hB₁⟩ := hB₂
  have hobj' : cf'.obj = orbitCompletedCut S
      ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)) :=
    hobj.trans h1
  exact ⟨cf', hobj', h2, hB₁⟩


include passage transparent hmap hμ hτ in
/-- **The selected fermion of the pointed cut category is braided** (Lemma 17.16): the form of
`exists_braidedCutFermion_of_label` with the fermion half-braiding packaged as `CutFermion.Braided`. -/
theorem exists_braidedCutFermion_of_label_braided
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
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A)) :
    ∃ cf : CutFermion S sq.square,
      cf.obj = orbitCompletedCut S
        ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)) ∧
      OrbitUnitCentral S ((completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj)) ∧
      cf.Braided := by
  have h := exists_braidedCutFermion_of_label D T F A J' τ passage Kf passageUnitary N S hb transparent hmap hμ hτ
    sq hTZ unit fl hf hold hbu hUnit hη
  obtain ⟨cf, h1, h2, h3⟩ := h
  exact ⟨cf, h1, h2, h3⟩

end SymPlGH.CompactOpening
