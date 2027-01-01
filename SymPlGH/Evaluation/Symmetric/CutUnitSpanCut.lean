module

public import SymPlGH.Evaluation.Symmetric.FermionCutUnitCentral
public import SymPlGH.Evaluation.Symmetric.CentreConjugationProducts
public import SymPlGH.Evaluation.Symmetric.FermionCutResolutionCentral
public import SymPlGH.Evaluation.Symmetric.OrbitCutTransparentScalar
public import SymPlGH.Evaluation.Symmetric.FermionSelectionPointFree

/-!
# Points of the image of a neutral sector at the pointed cut category are spanned by central points

See Lemma 17.16. The functor from the completed projection palette to the pointed cut category is full
and carries central arrows to central arrows for the carried half-braidings, and it carries the half-braiding of the
unit to the half-braiding of the unit. So the central spanning points of the trivial corner of the image of a neutral
object resolved by the unit and a pointless object (`cutUnit_span_of_resolution`) are carried to central spanning
points at the pointed cut category, with coefficients the endomorphisms of the unit (`cutUnit_span_at_cut`).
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

section UnitTransport

variable {A : Type*} [Category A] [Preadditive A] {B : Type*} [Category B] [Preadditive B]
  [MonoidalCategory B]

/-- **Central spanning points are carried by a full additive functor**: when the arrows `e i : I → X` span the
arrows `I → X` over the endomorphisms of `I`, their images are central and the functor is surjective on arrows
`I → X`, the images span the arrows `Φ I → Φ X` over the endomorphisms of `Φ I`. -/
theorem centralUnitSpan_transport (Φ : A ⥤ B) [Φ.Additive] {I X : A} {n : ℕ} (e : Fin n → (I ⟶ X))
    (hspan : ∀ u : I ⟶ X, ∃ w : Fin n → (I ⟶ I), u = ∑ i, w i ≫ e i)
    (hfull : ∀ t : Φ.obj I ⟶ Φ.obj X, ∃ g : I ⟶ X, Φ.map g = t)
    {bI : HalfBraiding (Φ.obj I)} {bX : HalfBraiding (Φ.obj X)} (hc : ∀ i, CentralHom bI bX (Φ.map (e i))) :
    ∃ u : Fin n → (Φ.obj I ⟶ Φ.obj X), (∀ i, CentralHom bI bX (u i)) ∧
      ∀ x : Φ.obj I ⟶ Φ.obj X, ∃ w : Fin n → (Φ.obj I ⟶ Φ.obj I), x = ∑ i, w i ≫ u i := by
  refine ⟨fun i => Φ.map (e i), hc, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hfull x
  obtain ⟨w, hw⟩ := hspan g
  refine ⟨fun i => Φ.map (w i), ?_⟩
  rw [← hg, hw, Φ.map_sum]
  exact Finset.sum_congr rfl fun i _ => Φ.map_comp _ _

/-- **Spans of image arrows are spans of all arrows through a full functor**: when every image of an arrow `L → X`,
read from an object `W = Φ L`, is a sum of the arrows `e i` composed after endomorphisms of `W`, so is every arrow
`W → Φ X`. -/
theorem span_of_imageSpan (Φ : A ⥤ B) {L X : A} {W : B} (hW : W = Φ.obj L) {n : ℕ} (e : Fin n → (W ⟶ Φ.obj X))
    (hs : ∀ v : L ⟶ X, ∃ c : Fin n → (W ⟶ W), eqToHom hW ≫ Φ.map v = ∑ i, c i ≫ e i)
    (hfull : ∀ t : Φ.obj L ⟶ Φ.obj X, ∃ v : L ⟶ X, Φ.map v = t) (y : W ⟶ Φ.obj X) :
    ∃ c : Fin n → (W ⟶ W), y = ∑ i, c i ≫ e i := by
  subst hW
  obtain ⟨v, hv⟩ := hfull y
  obtain ⟨c, hc⟩ := hs v
  exact ⟨c, hv.symm.trans ((Category.id_comp _).symm.trans hc)⟩

end UnitTransport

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


/-- An arrow central for a half-braiding is central for a half-braiding with the same braidings. -/
theorem centralHom_of_braiding_eq {Q : Type*} [Category Q] [MonoidalCategory Q] {X Y : Q} {b b' : HalfBraiding X}
    {c : HalfBraiding Y} {f : X ⟶ Y} (h : ∀ U, (b.β U).hom = (b'.β U).hom) (hf : CentralHom b' c f) :
    CentralHom b c f :=
  fun U => (hf U).trans (congrArg (· ≫ (U ◁ f)) (h U).symm)

/-- **The transparent scalars of the pointed cut category are scalars**, in the form of the fermion selection. -/
theorem cutRes_transparentScalars : CutTransparentScalars D T F J' Kf passageUnitary N S :=
  fun t ht => orbitCut_transparent_scalar S t ht

include passage transparent hmap hμ hτ in
/-- **The points of a neutral object resolved by the unit and a neutral fermion label are spanned by central points**
in the completed projection palette (Lemma 17.16): `cutUnit_span_of_resolution` with the pointless image
of the neutral fermion label. -/
theorem cutUnit_span_of_neutralFermion
    {Tk : (GradeProjectors.toStructuralGrading (DK)).Balanced}
    (unit : ScalarSimple (𝟙_ (Karoubi (O)))) (fl : InvertibleLabel (Karoubi (O)))
    (hf : (GradeProjectors.toStructuralGrading (DK)).NeutralFermion Tk unit fl)
    (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
      Functor.OplaxMonoidal.δ A X X)
    (hUnit : D.Homogeneous (𝟙_ C) 1)
    (hη : ∀ U : P, (Functor.OplaxMonoidal.η A ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
      ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A))
    {V : C} (hV : D.Homogeneous V 1)
    (r : FiniteResolution (fun b : Bool => if b then fl.obj else 𝟙_ (Karoubi (O)))
      ((toKaroubi (O)).obj ((src).obj V))) :
    ∃ (n : ℕ) (e : Fin n → (𝟙_ (M).Completed ⟶
        (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))))),
      (∀ i, CentralHom (𝟙_ (Center (M).Completed)).2
        (CStarNorm.completedHalfBraiding (D := DaggerKaroubi.monoidalDagger (DC)) (M)
          (T := completedProjectionNorm_tensorContractive (DO) N)
          (cornerHalfBraiding (DC) (N.completedHalfBraiding (openedHalfBraiding J' F (hb V hV) (transparent V hV)))))
        (e i)) ∧
      ∀ u : 𝟙_ (M).Completed ⟶
          (M).toCompleted.obj (trivialCorner (DC) (N.toCompleted.obj ((srcP).obj (A.obj V)))),
        ∃ w : Fin n → (𝟙_ (M).Completed ⟶ 𝟙_ (M).Completed), u = ∑ i, w i ≫ e i :=
  cutUnit_span_of_resolution D T F A J' τ passage Kf passageUnitary N hb transparent hmap hμ hτ hUnit hη hV r
    (fun g => completedImage_pointFree_of_neutralFermion D T F A J' τ passage Kf passageUnitary N unit fl hf hb hold
      transparent g)

include passage transparent hmap hμ hτ in
/-- **Every arrow from the fermion selected from a neutral fermion label into a neutral sector is spanned by central
arrows** (Lemma 17.16): `exists_cutFermionBraiding_central_of_label` with the arrows from the image of the
neutral fermion label to the unit vanishing, as adjoints of its vanishing points. -/
theorem exists_cutFermionBraiding_central_of_neutralFermion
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
      ((toKaroubi (O)).obj ((src).obj V))) :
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
  have hpt : ∀ g : 𝟙_ (M).Completed ⟶
      (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj), g = 0 :=
    fun g => completedImage_pointFree_of_neutralFermion D T F A J' τ passage Kf passageUnitary N unit fl hf hb hold
      transparent g
  have h0 : ∀ g : (completedProjectionFunctor (DO) N).obj ((IdempotentCompletion.liftFunctor (H)).obj fl.obj) ⟶
      𝟙_ (M).Completed, g = 0 := fun g =>
    ((M).dagger.adjoint_adjoint g).symm.trans
      ((congrArg (M).dagger.adjoint (hpt ((M).dagger.adjoint g))).trans (map_zero _))
  exact exists_cutFermionBraiding_central_of_label D T F A J' τ passage Kf passageUnitary N S hb transparent hmap hμ
    hτ sq hTZ unit fl hf hold hbu hUnit hη cf hcf hV r h0

end SymPlGH.CompactOpening
