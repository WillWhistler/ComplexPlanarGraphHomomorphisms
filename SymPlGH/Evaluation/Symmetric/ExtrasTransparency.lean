module

public import SymPlGH.Evaluation.Symmetric.ExtrasCentralFunctor

/-!
# The half-braiding by the extras on included palette objects

See Lemma 17.16 and Section 17. For a palette object `P` of total grade one,
the half-braiding by the extras (`extrasHalfBraiding`) on the inclusion of a palette object is the inclusion of the
braiding of the palette (`extras_hbIso_inclusion`); on `P` itself it is the image of the self-braiding
(`extras_hbIso_self`). Let `J'` be a central functor of the plus part into the palette with the extras with a
comparison `τ` of its central image with the inclusion of the plus part, through which its passages are the
half-braidings by the extras. Then `J'` intertwines the sector passages (`extras_passage_of_hbIso`), and the
half-braiding by the extras of a palette object of total grade one inverts the passage of every object of the plus
part past it (`extras_transparent`): both are of total grade one, so their monodromy is trivial.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] IdempotentCompletion.monoidal IdempotentCompletion.braided karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal paletteInclusionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive toExtComponentMonoidal
  IdempotentCompletion.liftFunctorMonoidal

variable {χ : K.ComponentDatum} (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G)

set_option maxHeartbeats 300000 in
/-- **The half-braiding by the extras on an included palette object is the included braiding.** -/
theorem extras_hbIso_inclusion (P : UnitPalette χ)
    (hP : P.obj.p ≫ (G.grades.projection 1).app P.obj.X = P.obj.p) (Z : UnitPalette χ) :
    Functor.LaxMonoidal.μ (paletteInclusion χ) P Z ≫ (paletteInclusion χ).map (β_ P Z).hom =
      (hbIso G hZ P hP ((paletteInclusion χ).obj Z)).hom ≫ Functor.LaxMonoidal.μ (paletteInclusion χ) Z P := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (Functor.LaxMonoidal.μ (paletteInclusion χ) P Z).hom.f ≫
      (toExtComponent χ).map ((P.obj.p ⊗ₘ Z.obj.p) ≫ (β_ P.obj.X Z.obj.X).hom) =
    hbQ₂ P ((paletteInclusion χ).obj Z) ≫ (Functor.LaxMonoidal.μ (paletteInclusion χ) Z P).hom.f
  rw [paletteInclusion_μ_f, paletteInclusion_μ_f]
  unfold hbQ₂
  have hr : cQ₂ P.obj.p (ambU ((paletteInclusion χ).obj Z)) = passQ₂ P.obj.p Z.obj.X := cQ₂_reading _ _
  rw [hr, passQ₂_def]
  have hE := congrArg (toExtComponent χ).map (braid_corner_D P.obj.idem Z.obj.idem)
  rw [Functor.map_comp (toExtComponent χ) (P.obj.p ⊗ₘ Z.obj.p),
    Functor.map_comp (toExtComponent χ) (_ ≫ _ ≫ _) (Z.obj.p ⊗ₘ P.obj.p),
    Functor.map_comp (toExtComponent χ) (P.obj.X ◁ Z.obj.p),
    Functor.map_comp (toExtComponent χ) (P.obj.p ▷ Z.obj.X),
    toExtComponent_tensorHom, toExtComponent_tensorHom, toExtComponent_whiskerLeft,
    toExtComponent_whiskerRight] at hE
  exact hE

/-- **The half-braiding by the extras of a palette object past itself** is the image of its self-braiding. -/
theorem extras_hbIso_self (P : UnitPalette χ) (hP : P.obj.p ≫ (G.grades.projection 1).app P.obj.X = P.obj.p) :
    (hbIso G hZ P hP ((paletteInclusion χ).obj P)).hom =
      Functor.LaxMonoidal.μ (paletteInclusion χ) P P ≫ (paletteInclusion χ).map (β_ P P).hom ≫
        Functor.OplaxMonoidal.δ (paletteInclusion χ) P P := by
  rw [← Category.assoc, extras_hbIso_inclusion G hZ P hP P, Category.assoc, Functor.Monoidal.μ_δ,
    Category.comp_id]


/-- A palette object of the neutral grade has total grade one. -/
theorem extras_grade_of_homogeneous {X : UnitPalette χ} (h : G.paletteGrades.Homogeneous X 1) :
    X.obj.p ≫ (G.grades.projection 1).app X.obj.X = X.obj.p :=
  (G.grades.karoubi_homogeneous_iff _ _).mp ((G.grades.karoubi.full_homogeneous_iff _).mp h)

variable [LeftRigidCategory (UnitPalette χ)] [IsIdempotentComplete (UnitPalette χ)]
  (T : G.paletteGrades.toStructuralGrading.Balanced)

variable {J' : G.paletteGrades.Even T ⥤ Center (UnitPalette₂ χ)}
  (τ : centralImage J' ≅ centralImage (G.paletteGrades.evenCenter T) ⋙ paletteInclusion χ)
  (hJ : ∀ (A : G.paletteGrades.Even T) (Y : UnitPalette₂ χ),
    (centralPassage J' A Y).hom ≫ (Y ◁ τ.hom.app A) =
      (τ.hom.app A ▷ Y) ≫ (hbIso G hZ A.obj (even_grade G T A) Y).hom)

attribute [local irreducible] paletteInclusion in
include hJ in
/-- **A central functor whose passages are the half-braidings by the extras intertwines the sector
passages.** -/
theorem extras_passage_of_hbIso :
    PreservesSectorPassage (K := paletteInclusion χ) (J := G.paletteGrades.evenCenter T) (J' := J') τ := by
  intro A Z
  have h1 := hJ A ((paletteInclusion χ).obj Z)
  have h2 := extras_hbIso_inclusion G hZ A.obj (even_grade G T A) Z
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (fun k => k ≫ Functor.LaxMonoidal.μ (paletteInclusion χ) Z A.obj) h1)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (fun k => (τ.hom.app A ▷ (paletteInclusion χ).obj Z) ≫ k) h2.symm))

/-- **The half-braidings by the extras of two palette objects of total grade one are inverse on their
inclusions**: their monodromy is trivial. -/
theorem extras_hbIso_monodromy (A : G.paletteGrades.Even T) {X : UnitPalette χ}
    (hX : G.paletteGrades.Homogeneous X 1) :
    (hbIso G hZ A.obj (even_grade G T A) ((paletteInclusion χ).obj X)).hom ≫
      (hbIso G hZ X (extras_grade_of_homogeneous G hX) ((paletteInclusion χ).obj A.obj)).hom = 𝟙 _ := by
  rw [← cancel_mono (Functor.LaxMonoidal.μ (paletteInclusion χ) A.obj X), Category.assoc,
    ← extras_hbIso_inclusion G hZ X (extras_grade_of_homogeneous G hX) A.obj, ← Category.assoc,
    ← extras_hbIso_inclusion G hZ A.obj (even_grade G T A) X, Category.assoc,
    ← CategoryTheory.Functor.map_comp, T.neutral_transparent _ A.property.1 X, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp]

attribute [local irreducible] paletteInclusion in
include hJ in
/-- **The half-braiding by the extras of a palette object of total grade one inverts the passage of every
object of the plus part past it** (Section 17): transported along `τ`, both are half-braidings by the extras of
objects of total grade one. -/
theorem extras_transparent {X : UnitPalette χ} (hX : G.paletteGrades.Homogeneous X 1) (B : G.paletteGrades.Even T) :
    (centralPassage J' B ((paletteInclusion χ).obj X)).inv =
      (hbIso G hZ X (extras_grade_of_homogeneous G hX) ((centralImage J').obj B)).hom := by
  have nat : ((paletteInclusion χ).obj X ◁ τ.hom.app B) ≫
      (hbIso G hZ X (extras_grade_of_homogeneous G hX) ((paletteInclusion χ).obj B.obj)).hom =
      (hbIso G hZ X (extras_grade_of_homogeneous G hX) ((centralImage J').obj B)).hom ≫
        (τ.hom.app B ▷ (paletteInclusion χ).obj X) :=
    (extrasHalfBraiding G hZ X (extras_grade_of_homogeneous G hX)).naturality (τ.hom.app B)
  have mono := extras_hbIso_monodromy G hZ T B hX
  have key := ((Category.assoc _ _ _).trans
    ((congrArg (fun k => (centralPassage J' B ((paletteInclusion χ).obj X)).hom ≫ k) nat.symm).trans
    ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫
        (hbIso G hZ X (extras_grade_of_homogeneous G hX) ((paletteInclusion χ).obj B.obj)).hom)
      (hJ B ((paletteInclusion χ).obj X))).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (fun k => (τ.hom.app B ▷ (paletteInclusion χ).obj X) ≫ k) mono).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)))))))
  exact Iso.inv_ext ((cancel_mono (whiskerRightIso (τ.app B) ((paletteInclusion χ).obj X)).hom).mp key)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
