module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteCentre
public import SymPlGH.Evaluation.Symmetric.ReadingOrbitCutSectors

/-!
# The neutral part of the strand as a sector of the second opening

Lemma 17.16 (`N = V_0` is the neutral algebra, projected out by `P_0`; it lies in `D_0`, so its even part splits
into units with trivial passage), Lemmas 17.8 and 17.19 (the actual projection `P_N` onto `N`, the vacuum atom
`P_0`). The range of the neutral grade projector `P̂_0` on the
strand of a unit component is an object of the
palette of the unit component (`stateNeutralObj`); it is neutral, and even when the twist is trivial on it, so it is
an object of the even part `ℰ` opened by the second opening (`stateNeutralEven`). Its inclusion into the strand of
the palette with the extras is an isometry (`stateNeutralIncl₂_comp_adjoint`) whose range projection is the included
neutral grade projector (`stateNeutralIncl₂_adjoint_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

/-- **A monoidal identification of two lax monoidal functors carries the image of a product**: for a monoidal natural
isomorphism `τ : F₁ ≅ F₂`, `(τ ⊗ τ) μ₂ F₂(f) τ⁻¹ = μ₁ F₁(f)`. -/
theorem monoidalIso_mul {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [Category C₂] [MonoidalCategory C₂]
    {F₁ F₂ : C₁ ⥤ C₂} [F₁.LaxMonoidal] [F₂.LaxMonoidal] (τ : F₁ ≅ F₂) [NatTrans.IsMonoidal τ.hom] {X : C₁}
    (f : X ⊗ X ⟶ X) :
    (τ.hom.app X ⊗ₘ τ.hom.app X) ≫ Functor.LaxMonoidal.μ F₂ X X ≫ F₂.map f ≫ τ.inv.app X =
      Functor.LaxMonoidal.μ F₁ X X ≫ F₁.map f := by
  calc (τ.hom.app X ⊗ₘ τ.hom.app X) ≫ Functor.LaxMonoidal.μ F₂ X X ≫ F₂.map f ≫ τ.inv.app X
      = (Functor.LaxMonoidal.μ F₁ X X ≫ τ.hom.app (X ⊗ X)) ≫ F₂.map f ≫ τ.inv.app X := by
        rw [NatTrans.IsMonoidal.tensor]
        simp only [Category.assoc]
    _ = Functor.LaxMonoidal.μ F₁ X X ≫ F₁.map f ≫ τ.hom.app X ≫ τ.inv.app X := by
        rw [Category.assoc, ← τ.hom.naturality_assoc]
    _ = Functor.LaxMonoidal.μ F₁ X X ≫ F₁.map f := by rw [Iso.hom_inv_id_app, Category.comp_id]

/-- **A monoidal identification of two lax monoidal functors carries the image of a unit**:
`ε₂ F₂(g) τ⁻¹ = ε₁ F₁(g)`. -/
theorem monoidalIso_unit {C₁ C₂ : Type*} [Category C₁] [MonoidalCategory C₁] [Category C₂] [MonoidalCategory C₂]
    {F₁ F₂ : C₁ ⥤ C₂} [F₁.LaxMonoidal] [F₂.LaxMonoidal] (τ : F₁ ≅ F₂) [NatTrans.IsMonoidal τ.hom] {X : C₁}
    (g : 𝟙_ C₁ ⟶ X) :
    Functor.LaxMonoidal.ε F₂ ≫ F₂.map g ≫ τ.inv.app X = Functor.LaxMonoidal.ε F₁ ≫ F₁.map g := by
  rw [← NatTrans.IsMonoidal.unit (τ := τ.hom), Category.assoc, ← τ.hom.naturality_assoc, Iso.hom_inv_id_app,
    Category.comp_id]

/-- **A product conjugated through an isometric inclusion**: with `o ≫ n = 1`, the inclusion `a ≫ i ≫ o` on both
legs, the product `(n ⊗ n) m o` and the coinclusion `n ≫ j ≫ b` compose to `(a ⊗ a) r b` when `(i ⊗ i) m j = r`. -/
theorem conj_tensor_mul {C : Type*} [Category C] [MonoidalCategory C] {X Y W V : C} (a : X ⟶ Y) (i : Y ⟶ W)
    (o : W ⟶ V) (n : V ⟶ W) (hon : o ≫ n = 𝟙 W) (m : W ⊗ W ⟶ W) (j : W ⟶ Y) (b : Y ⟶ X) (r : Y ⊗ Y ⟶ Y)
    (h : (i ⊗ₘ i) ≫ m ≫ j = r) :
    ((a ≫ i ≫ o) ⊗ₘ (a ≫ i ≫ o)) ≫ ((n ⊗ₘ n) ≫ m ≫ o) ≫ (n ≫ j ≫ b) = (a ⊗ₘ a) ≫ r ≫ b := by
  have hon2 : (o ⊗ₘ o) ≫ (n ⊗ₘ n) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hon, id_tensorHom_id]
  calc ((a ≫ i ≫ o) ⊗ₘ (a ≫ i ≫ o)) ≫ ((n ⊗ₘ n) ≫ m ≫ o) ≫ (n ≫ j ≫ b)
      = (a ⊗ₘ a) ≫ (i ⊗ₘ i) ≫ ((o ⊗ₘ o) ≫ (n ⊗ₘ n)) ≫ m ≫ (o ≫ n) ≫ j ≫ b := by
        simp only [← tensorHom_comp_tensorHom, Category.assoc]
    _ = (a ⊗ₘ a) ≫ ((i ⊗ₘ i) ≫ m ≫ j) ≫ b := by
        rw [hon2, hon]
        simp only [Category.id_comp, Category.assoc]
    _ = (a ⊗ₘ a) ≫ r ≫ b := by rw [h]

/-- **A unit conjugated through an isometric inclusion**: with `o ≫ n = 1`, `(e o)(n j b) = r b` when `e j = r`. -/
theorem conj_unit_mul {C : Type*} [Category C] {I Y W V X : C} (e : I ⟶ W) (o : W ⟶ V) (n : V ⟶ W)
    (hon : o ≫ n = 𝟙 W) (j : W ⟶ Y) (b : Y ⟶ X) (r : I ⟶ Y) (h : e ≫ j = r) :
    (e ≫ o) ≫ (n ≫ j ≫ b) = r ≫ b := by
  rw [Category.assoc, ← Category.assoc o n, hon, Category.id_comp, ← Category.assoc, h]

/-- **An isometric inclusion through an isometry**: with `o ≫ n = 1`, `i ≫ j = 1` and `a ≫ b = 1`,
`(a ≫ i ≫ o) ≫ (n ≫ j ≫ b) = 1`. -/
theorem conj_isometry {C : Type*} [Category C] {X Y W V : C} (a : X ⟶ Y) (i : Y ⟶ W) (o : W ⟶ V) (n : V ⟶ W)
    (hon : o ≫ n = 𝟙 W) (j : W ⟶ Y) (hij : i ≫ j = 𝟙 Y) (b : Y ⟶ X) (hab : a ≫ b = 𝟙 X) :
    (a ≫ i ≫ o) ≫ (n ≫ j ≫ b) = 𝟙 X := by
  rw [Category.assoc, Category.assoc, ← Category.assoc o n, hon, Category.id_comp, ← Category.assoc i j, hij,
    Category.id_comp, hab]

/-- **The range projection of an isometric inclusion through an isometry**: with `b ≫ a = 1`,
`(n ≫ j ≫ b) ≫ (a ≫ i ≫ o) = n ≫ (j ≫ i) ≫ o`. -/
theorem conj_range {C : Type*} [Category C] {X Y W V : C} (a : X ⟶ Y) (i : Y ⟶ W) (o : W ⟶ V) (n : V ⟶ W)
    (j : W ⟶ Y) (b : Y ⟶ X) (hba : b ≫ a = 𝟙 Y) :
    (n ≫ j ≫ b) ≫ (a ≫ i ≫ o) = n ≫ (j ≫ i) ≫ o := by
  rw [Category.assoc, Category.assoc, ← Category.assoc b a, hba, Category.id_comp, Category.assoc]

/-- **A tensor square of conjugated maps followed by a conjugated product** is the conjugate of the tensor square
followed by the product: with `o ≫ n = 1`, `((n p o) ⊗ (n p o)) ((n ⊗ n) m o) = (n ⊗ n) ((p ⊗ p) m) o`. -/
theorem conj_tensor_comp {C : Type*} [Category C] [MonoidalCategory C] {V W : C} (n : V ⟶ W) (o : W ⟶ V)
    (hon : o ≫ n = 𝟙 W) (p : W ⟶ W) (m : W ⊗ W ⟶ W) :
    ((n ≫ p ≫ o) ⊗ₘ (n ≫ p ≫ o)) ≫ ((n ⊗ₘ n) ≫ m ≫ o) = (n ⊗ₘ n) ≫ ((p ⊗ₘ p) ≫ m) ≫ o := by
  have h2 : (o ⊗ₘ o) ≫ (n ⊗ₘ n) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hon, id_tensorHom_id]
  calc ((n ≫ p ≫ o) ⊗ₘ (n ≫ p ≫ o)) ≫ ((n ⊗ₘ n) ≫ m ≫ o)
      = (n ⊗ₘ n) ≫ (p ⊗ₘ p) ≫ ((o ⊗ₘ o) ≫ (n ⊗ₘ n)) ≫ m ≫ o := by
        simp only [← tensorHom_comp_tensorHom, Category.assoc]
    _ = (n ⊗ₘ n) ≫ ((p ⊗ₘ p) ≫ m) ≫ o := by rw [h2, Category.id_comp, Category.assoc]

/-- **The adjoint square of a conjugated map**: with `o ≫ n = 1` and `n^* = o`,
`((n ⊗ n) Y o)^* ((n ⊗ n) Y o) = n (Y^* Y) o`. -/
theorem conj_adjoint_comp_self {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    (d : MonoidalDagger C) {V W : C} (n : V ⟶ W) (o : W ⟶ V) (hon : o ≫ n = 𝟙 W) (hno : d.adjoint n = o)
    (Y : W ⊗ W ⟶ W) :
    d.adjoint ((n ⊗ₘ n) ≫ Y ≫ o) ≫ ((n ⊗ₘ n) ≫ Y ≫ o) = n ≫ (d.adjoint Y ≫ Y) ≫ o := by
  have hon' : d.adjoint o = n := by rw [← hno, d.adjoint_adjoint]
  have h2 : (o ⊗ₘ o) ≫ (n ⊗ₘ n) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hon, id_tensorHom_id]
  rw [d.adjoint_comp, d.adjoint_comp, hon', SymPlGH.ComplexDagger.DaggerKaroubi.adjoint_tensor, hno]
  simp only [Category.assoc]
  rw [reassoc_of% h2]

/-- A scalar on a conjugated map moves inside the conjugation. -/
theorem smul_conj_comp {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {X Y Z W : C} (c : ℂ) (a : X ⟶ Y)
    (f : Y ⟶ Z) (b : Z ⟶ W) : c • (a ≫ f ≫ b) = a ≫ (c • f) ≫ b := by
  rw [Linear.smul_comp, Linear.comp_smul]

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.CompactOpening
open SymPlGH.Tensor.Opening SymPlGH.ComplexDagger SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))
  {Φ : TypedFamily (liftAlph L P.hdiag P.frt)} {Kin : Structural.CodeOpeningInput Φ.passage}
  (Kc : CodeOpeningData Φ Kin)
  (hG : ∀ A, PassesExtras (Φ := Φ) (E := LineExtra P words) (t := lineExtraMat P words)
    ((centralImage Kc.J).obj A))
  (char : letI := (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedMonoidal₂
      UnitCharacter (Kc.extensionOfPassing (LineExtra P words) (lineExtraMat P words) hG).openedDagger₂)
  (D₁ : LetterDuals (liftAlph L P.hdiag P.frt))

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

local notation "χ" => stateDatum P words Kc hG char

set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char))
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

/-! ## The neutral part of the strand -/

/-- **The neutral part of the strand**: the range of the neutral grade projector on the strand of the unit
component, an object of its palette. -/
def stateNeutralObj
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) : UnitPalette χ :=
  ⟨⟨(toComponent χ).obj Kc.openedStrand, (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand),
    G.grades.idempotent _ 1⟩, hsa⟩

variable {P words Kc hG char G}

/-- The neutral object of the strand is homogeneous of grade one. -/
theorem stateNeutralObj_homogeneous
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) :
    G.paletteGrades.Homogeneous (stateNeutralObj P words Kc hG char G hsa) 1 :=
  (GradeProjectors.full_homogeneous_iff (P := projectionProperty (Kc.componentDagger χ).toComplexDagger)
    G.grades.karoubi).mpr ((G.grades.karoubi_homogeneous_iff _ _).mpr (G.grades.idempotent _ 1))

variable {T' : G.paletteGrades.toStructuralGrading.Balanced}

attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

/-- **The neutral part of the strand as an object of the even part**, when the twist is trivial on it. -/
def stateNeutralEven
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) : G.paletteGrades.Even T' :=
  ⟨stateNeutralObj P words Kc hG char G hsa, ⟨stateNeutralObj_homogeneous hsa, htw⟩⟩

/-- **The inclusion of the neutral part into the strand of the palette with the extras**: the neutral grade
projector, from its range into the whole strand. -/
def stateNeutralIncl₂
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) :
    (paletteInclusion χ).obj (stateNeutralObj P words Kc hG char G hsa) ⟶
      (pIχ).obj ((toExtComponent χ).obj ((toComponent χ).obj Kc.openedStrand)) :=
  ObjectProperty.homMk ⟨(toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)), by
    change (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) ≫
        (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) ≫ 𝟙 _ =
      (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    rw [← Functor.map_comp_assoc, G.grades.idempotent, Category.comp_id]⟩

/-- The neutral inclusion followed by its adjoint is the identity: the inclusion is an isometry. -/
theorem stateNeutralIncl₂_comp_adjoint
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) :
    stateNeutralIncl₂ hsa ≫ (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  change (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) ≫
      (component₂Dagger χ).adjoint ((toExtComponent χ).map
        ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))) =
    (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
  rw [← toExtComponent_adjoint, hsa, ← Functor.map_comp, G.grades.idempotent]

/-- The adjoint of the neutral inclusion followed by the inclusion is the image of the grade-one
    projection. -/
theorem stateNeutralIncl₂_adjoint_comp
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) :
    (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) ≫ stateNeutralIncl₂ hsa =
      (pIχ).map ((toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))) := by
  apply DaggerKaroubi.underlying_injective
  change (component₂Dagger χ).adjoint ((toExtComponent χ).map
        ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))) ≫
      (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
    (toExtComponent χ).map ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
  rw [← toExtComponent_adjoint, hsa, ← Functor.map_comp, G.grades.idempotent]


/-! ## The product and the unit of the neutral part -/

set_option quotPrecheck false in
local notation "Sχ" => (toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand

set_option quotPrecheck false in
local notation "P₁" =>
  (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)

/-- **The product of the neutral part** (Lemma 17.19): the product of the strand of the unit component cut down by the
neutral grade projector on its three legs, `P₁ μ (P₁ ⊗ P₁)`, a map of the even part. -/
def stateNeutralEvenMul
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    stateNeutralEven hsa htw ⊗ stateNeutralEven hsa htw ⟶ stateNeutralEven hsa htw :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ⟨(P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁, by
      change (P₁ ⊗ₘ P₁) ≫ ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁) ≫ P₁ =
        (P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁
      rw [Category.assoc, Category.assoc, G.grades.idempotent, tensorHom_comp_tensorHom_assoc,
        G.grades.idempotent]⟩)

/-- **The unit of the neutral part** (Lemma 17.19): the unit of the strand of the unit component followed by the neutral
grade projector, a map of the even part. -/
def stateNeutralEvenUnit
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    𝟙_ (G.paletteGrades.Even T') ⟶ stateNeutralEven hsa htw :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ⟨componentUnitA P words Kc hG char G ≫ P₁, by
      change 𝟙 _ ≫ (componentUnitA P words Kc hG char G ≫ P₁) ≫ P₁ = componentUnitA P words Kc hG char G ≫ P₁
      rw [Category.id_comp, Category.assoc, G.grades.idempotent]⟩)

set_option maxHeartbeats 1000000 in
/-- **The included neutral part carries the product of the strand to its own product**: the inclusions of the neutral
part, the included product of the strand and the adjoint inclusion compose to the image of the product of the neutral
part under the inclusion of the even part, through its tensor comparison. -/
theorem stateNeutralIncl₂_mul
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    (stateNeutralIncl₂ hsa ⊗ₘ stateNeutralIncl₂ hsa) ≫
        (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G))) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) =
      Functor.LaxMonoidal.μ (evenIncl G T') (stateNeutralEven hsa htw) (stateNeutralEven hsa htw) ≫
        (evenIncl G T').map (stateNeutralEvenMul hsa htw) := by
  have hc : ∀ {X Y Z : UnitPalette₂ χ} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom.f = f.hom.f ≫ g.hom.f :=
    fun _ _ => rfl
  have ht : ∀ {X Y X' Y' : UnitPalette₂ χ} (f : X ⟶ Y) (g : X' ⟶ Y'), (f ⊗ₘ g).hom.f = f.hom.f ⊗ₘ g.hom.f :=
    fun _ _ => rfl
  have hpI : ∀ {X Y : Component₂ χ} (g : X ⟶ Y), ((pIχ).map g).hom.f = g := fun _ => rfl
  have hi : (stateNeutralIncl₂ hsa).hom.f = (toExtComponent χ).map P₁ := rfl
  have hadj : ((paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa)).hom.f =
      (component₂Dagger χ).adjoint ((toExtComponent χ).map P₁) := rfl
  have hmap : ((evenIncl G T').map (stateNeutralEvenMul hsa htw)).hom.f =
      (toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁) := rfl
  have hμ : (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ)).hom.f = 𝟙 _ := by
    change (IdempotentCompletion.includeTensorIso _ _).hom.f = _
    exact IdempotentCompletion.includeTensorIso_hom_f _ _
  have hE : (Functor.LaxMonoidal.μ (evenIncl G T') (stateNeutralEven hsa htw) (stateNeutralEven hsa htw)).hom.f =
      (toExtComponent χ).map P₁ ⊗ₘ (toExtComponent χ).map P₁ :=
    evenIncl_μ_f G T' _ _
  have hP2 : ((toExtComponent χ).map P₁ ⊗ₘ (toExtComponent χ).map P₁) ≫
      ((toExtComponent χ).map P₁ ⊗ₘ (toExtComponent χ).map P₁) =
      (toExtComponent χ).map P₁ ⊗ₘ (toExtComponent χ).map P₁ := by
    rw [tensorHom_comp_tensorHom, ← Functor.map_comp, G.grades.idempotent]
  have e := toExtComponent_tensorHom χ P₁ P₁
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  simp only [hc, ht, hi, hadj, hmap, hμ, hE, Category.assoc, Functor.map_comp]
  rw [← toExtComponent_adjoint, hsa]
  erw [e, Category.id_comp, hpI, reassoc_of% hP2]
  rfl

set_option maxHeartbeats 400000 in
/-- **The included neutral part carries the unit of the strand to its own unit.** -/
theorem stateNeutralIncl₂_unit
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    (Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map ((toExtComponent χ).map (componentUnitA P words Kc hG char G))) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) =
      Functor.LaxMonoidal.ε (evenIncl G T') ≫ (evenIncl G T').map (stateNeutralEvenUnit hsa htw) := by
  have hc : ∀ {X Y Z : UnitPalette₂ χ} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom.f = f.hom.f ≫ g.hom.f :=
    fun _ _ => rfl
  have hpI : ∀ {X Y : Component₂ χ} (g : X ⟶ Y), ((pIχ).map g).hom.f = g := fun _ => rfl
  have hadj : ((paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa)).hom.f =
      (component₂Dagger χ).adjoint ((toExtComponent χ).map P₁) := rfl
  have hmap : ((evenIncl G T').map (stateNeutralEvenUnit hsa htw)).hom.f =
      (toExtComponent χ).map (componentUnitA P words Kc hG char G ≫ P₁) := rfl
  have hε : (Functor.LaxMonoidal.ε pIχ).hom.f = 𝟙 _ := rfl
  have hE : (Functor.LaxMonoidal.ε (evenIncl G T')).hom.f = 𝟙 _ := evenIncl_ε_f G T'
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  simp only [hc, hadj, hmap, hε, hE, Category.assoc, Functor.map_comp]
  rw [← toExtComponent_adjoint, hsa]
  erw [hpI]
  rfl

/-! ## The neutral part as a sector of the second opening -/

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

section Sector

variable {J' : G.paletteGrades.Even T' ⥤ Center (UnitPalette₂ (stateDatum P words Kc hG char))} [J'.Braided]

/-- **The neutral sector in the strand of the palette with the extras** (Lemma 17.19): the identification `τ` of
the central image of the neutral part with its inclusion, followed by the inclusion into the strand and the
identification of the strand ranges. -/
def stateNeutralι (τ : centralImage J' ≅ evenIncl G T')
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    (centralImage J').obj (stateNeutralEven hsa htw) ⟶ (statePaletteReading P words Kc hG char D₁).w αA :=
  τ.hom.app (stateNeutralEven hsa htw) ≫ stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char

set_option maxHeartbeats 500000 in
/-- The adjoint of the neutral sector, for a unitary identification `τ`. -/
theorem stateNeutralι_adjoint (τ : centralImage J' ≅ evenIncl G T')
    (hτ : ∀ X, (paletteDagger₂ χ).adjoint (τ.hom.app X) = τ.inv.app X)
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    (paletteDagger₂ χ).adjoint (stateNeutralι D₁ τ hsa htw) =
      stateStrandIn P words Kc hG char ≫ (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) ≫
        τ.inv.app (stateNeutralEven hsa htw) :=
  ((paletteDagger₂ χ).adjoint_comp (τ.hom.app (stateNeutralEven hsa htw))
      (stateNeutralIncl₂ hsa ≫ stateStrandOut P words Kc hG char)).trans
    ((congrArg₂ (· ≫ ·)
      (((paletteDagger₂ χ).adjoint_comp (stateNeutralIncl₂ hsa) (stateStrandOut P words Kc hG char)).trans
        (congrArg (· ≫ (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa))
          ((congrArg (paletteDagger₂ χ).adjoint (stateStrandIn_adjoint P words Kc hG char).symm).trans
            ((paletteDagger₂ χ).adjoint_adjoint (stateStrandIn P words Kc hG char)))))
      (hτ (stateNeutralEven hsa htw))).trans (Category.assoc _ _ _))

/-- **The neutral sector is an isometry.** -/
theorem stateNeutralι_comp_adjoint (τ : centralImage J' ≅ evenIncl G T')
    (hτ : ∀ X, (paletteDagger₂ χ).adjoint (τ.hom.app X) = τ.inv.app X)
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    stateNeutralι D₁ τ hsa htw ≫ (paletteDagger₂ χ).adjoint (stateNeutralι D₁ τ hsa htw) = 𝟙 _ := by
  rw [stateNeutralι_adjoint D₁ τ hτ hsa htw]
  exact conj_isometry _ _ _ _ (stateStrandOut_comp_in P words Kc hG char) _ (stateNeutralIncl₂_comp_adjoint hsa) _
    (τ.hom_inv_id_app _)

set_option maxHeartbeats 500000 in
/-- **The range projection of the neutral sector** is the included neutral grade projector, conjugated by the
identifications of the strand ranges. -/
theorem stateNeutralι_adjoint_comp (τ : centralImage J' ≅ evenIncl G T')
    (hτ : ∀ X, (paletteDagger₂ χ).adjoint (τ.hom.app X) = τ.inv.app X)
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    (paletteDagger₂ χ).adjoint (stateNeutralι D₁ τ hsa htw) ≫ stateNeutralι D₁ τ hsa htw =
      stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
        stateStrandOut P words Kc hG char := by
  rw [stateNeutralι_adjoint D₁ τ hτ hsa htw]
  exact (conj_range (τ.hom.app (stateNeutralEven hsa htw)) (stateNeutralIncl₂ hsa) (stateStrandOut P words Kc hG char)
    (stateStrandIn P words Kc hG char) ((paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa))
    (τ.inv.app (stateNeutralEven hsa htw)) (τ.inv_hom_id_app _)).trans
    (congrArg (fun t => stateStrandIn P words Kc hG char ≫ t ≫ stateStrandOut P words Kc hG char)
      (stateNeutralIncl₂_adjoint_comp hsa))

set_option maxHeartbeats 400000 in
/-- **The product of the strand on the neutral sector** (Lemma 17.19): the neutral sector on both legs, the read
product of the strand and the adjoint neutral sector compose to the image of the product of the neutral part under
the central image of `J'`, through its tensor comparison, for a monoidal unitary identification `τ`. -/
theorem stateNeutralι_mulReadA (τ : centralImage J' ≅ evenIncl G T') [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ X, (paletteDagger₂ χ).adjoint (τ.hom.app X) = τ.inv.app X)
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    (stateNeutralι D₁ τ hsa htw ⊗ₘ stateNeutralι D₁ τ hsa htw) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralι D₁ τ hsa htw) =
      Functor.LaxMonoidal.μ (centralImage J') (stateNeutralEven hsa htw) (stateNeutralEven hsa htw) ≫
        (centralImage J').map (stateNeutralEvenMul hsa htw) := by
  rw [stateNeutralι_adjoint D₁ τ hτ hsa htw, statePalette_mulReadA P words Kc hG char D₁ G]
  refine (conj_tensor_mul _ _ _ _ (stateStrandOut_comp_in P words Kc hG char) _ _ _ _
    (stateNeutralIncl₂_mul hsa htw)).trans ?_
  exact (congrArg ((τ.hom.app _ ⊗ₘ τ.hom.app _) ≫ ·) (Category.assoc _ _ _)).trans
    (monoidalIso_mul τ (stateNeutralEvenMul hsa htw))

set_option maxHeartbeats 300000 in
/-- **The unit of the strand on the neutral sector** (Lemma 17.19): the read unit of the strand followed by the
adjoint neutral sector is the image of the unit of the neutral part under the central image of `J'`, through its
unit comparison. -/
theorem stateNeutralι_unitReadA (τ : centralImage J' ≅ evenIncl G T') [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ X, (paletteDagger₂ χ).adjoint (τ.hom.app X) = τ.inv.app X)
    (hsa : (Kc.componentDagger χ).adjoint ((G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand)) =
      (G.grades.projection 1).app ((toComponent χ).obj Kc.openedStrand))
    (htw : T'.twist.app (stateNeutralObj P words Kc hG char G hsa) = 𝟙 _) :
    unitReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralι D₁ τ hsa htw) =
      Functor.LaxMonoidal.ε (centralImage J') ≫ (centralImage J').map (stateNeutralEvenUnit hsa htw) := by
  rw [stateNeutralι_adjoint D₁ τ hτ hsa htw, statePalette_unitReadA P words Kc hG char D₁ G]
  refine (conj_unit_mul _ _ _ (stateStrandOut_comp_in P words Kc hG char) _ _ _
    (stateNeutralIncl₂_unit hsa htw)).trans ?_
  exact (Category.assoc _ _ _).trans (monoidalIso_unit τ (stateNeutralEvenUnit hsa htw))

end Sector

/-! ## The neutral projector and the product of the strand -/

section NeutralProduct

/-- **The included product cut down by the included neutral projector on its inputs** is the inclusion of the cut
down product of the unit component. -/
theorem stateNeutral_projMul :
    ((pIχ).map ((toExtComponent χ).map P₁) ⊗ₘ (pIχ).map ((toExtComponent χ).map P₁)) ≫
        Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
        (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G)) =
      Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
        (pIχ).map ((toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G)) := by
  have hc : ∀ {X Y Z : UnitPalette₂ χ} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom.f = f.hom.f ≫ g.hom.f :=
    fun _ _ => rfl
  have ht : ∀ {X Y X' Y' : UnitPalette₂ χ} (f : X ⟶ Y) (g : X' ⟶ Y'), (f ⊗ₘ g).hom.f = f.hom.f ⊗ₘ g.hom.f :=
    fun _ _ => rfl
  have hpI : ∀ {X Y : Component₂ χ} (g : X ⟶ Y), ((pIχ).map g).hom.f = g := fun _ => rfl
  have hμ : (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ)).hom.f = 𝟙 _ := by
    change (IdempotentCompletion.includeTensorIso _ _).hom.f = _
    exact IdempotentCompletion.includeTensorIso_hom_f _ _
  have e := toExtComponent_tensorHom χ P₁ P₁
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  simp only [hc, ht, hμ, Functor.map_comp]
  erw [Category.id_comp, Category.id_comp, e]
  rfl

/-- The adjoint square of the included cut down product, scaled, is the inclusion of the scaled adjoint square. -/
theorem stateNeutral_projMul_adjoint_smul (c : ℂ) :
    c • ((paletteDagger₂ χ).adjoint
        (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G))) ≫
      (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G)))) =
      (pIχ).map ((toExtComponent χ).map (c • ((Kc.componentDagger χ).adjoint ((P₁ ⊗ₘ P₁) ≫
        componentMulA P words Kc hG char G) ≫ ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G)))) := by
  have hs : ∀ {X Y : UnitPalette₂ χ} (f : X ⟶ Y), (c • f).hom.f = c • f.hom.f := fun _ => rfl
  have hc : ∀ {X Y Z : UnitPalette₂ χ} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom.f = f.hom.f ≫ g.hom.f :=
    fun _ _ => rfl
  have hadj : ∀ {X Y : UnitPalette₂ χ} (f : X ⟶ Y),
      ((paletteDagger₂ χ).adjoint f).hom.f = (component₂Dagger χ).adjoint f.hom.f := fun _ => rfl
  have hμ : (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ)).hom.f = 𝟙 _ := by
    change (IdempotentCompletion.includeTensorIso _ _).hom.f = _
    exact IdempotentCompletion.includeTensorIso_hom_f _ _
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  simp only [hs, hc, hadj, hμ]
  erw [Category.id_comp]
  show c • ((component₂Dagger χ).adjoint ((toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G)) ≫
      (toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G)) =
    (toExtComponent χ).map (c • ((Kc.componentDagger χ).adjoint ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G) ≫
      ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G)))
  rw [toExtComponent_map_smul, ← toExtComponent_adjoint, ← Functor.map_comp]

set_option maxHeartbeats 400000 in
/-- **The included product cut down to the neutral part is a coisometry onto it up to the number of grades**
(`√s μ_ab` onto `V_(a+b)` at `a = b = 1`, conjugated to the strand of the palette with the extras). -/
theorem stateNeutralProj_coisometry :
    ((Fintype.card G.Γ : ℕ) : ℂ) •
        ((paletteDagger₂ χ).adjoint
            (((stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
                stateStrandOut P words Kc hG char) ⊗ₘ
              (stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
                stateStrandOut P words Kc hG char)) ≫ mulReadA P words (statePaletteReading P words Kc hG char D₁)) ≫
          (((stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
                stateStrandOut P words Kc hG char) ⊗ₘ
              (stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
                stateStrandOut P words Kc hG char)) ≫ mulReadA P words (statePaletteReading P words Kc hG char D₁))) =
      stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫ stateStrandOut P words Kc hG char := by
  have hX : ((stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
          stateStrandOut P words Kc hG char) ⊗ₘ
        (stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
          stateStrandOut P words Kc hG char)) ≫ mulReadA P words (statePaletteReading P words Kc hG char D₁) =
      (stateStrandIn P words Kc hG char ⊗ₘ stateStrandIn P words Kc hG char) ≫
        (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G))) ≫
        stateStrandOut P words Kc hG char :=
    (congrArg (fun t => ((stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
          stateStrandOut P words Kc hG char) ⊗ₘ
        (stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map P₁) ≫
          stateStrandOut P words Kc hG char)) ≫ t) (statePalette_mulReadA P words Kc hG char D₁ G)).trans
      ((conj_tensor_comp (stateStrandIn P words Kc hG char) (stateStrandOut P words Kc hG char)
        (stateStrandOut_comp_in P words Kc hG char) ((pIχ).map ((toExtComponent χ).map P₁))
        (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G)))).trans
        (congrArg (fun t => (stateStrandIn P words Kc hG char ⊗ₘ stateStrandIn P words Kc hG char) ≫ t ≫
          stateStrandOut P words Kc hG char) (stateNeutral_projMul (G := G))))
  rw [hX]
  refine (congrArg (fun t => ((Fintype.card G.Γ : ℕ) : ℂ) • t)
    (conj_adjoint_comp_self (paletteDagger₂ χ) (stateStrandIn P words Kc hG char)
      (stateStrandOut P words Kc hG char) (stateStrandOut_comp_in P words Kc hG char)
      (stateStrandIn_adjoint P words Kc hG char)
      (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G))))).trans ?_
  have hmove : ∀ Z : (pIχ).obj ((toExtComponent χ).obj Sχ) ⟶ (pIχ).obj ((toExtComponent χ).obj Sχ),
      ((Fintype.card G.Γ : ℕ) : ℂ) • (stateStrandIn P words Kc hG char ≫ Z ≫ stateStrandOut P words Kc hG char) =
        stateStrandIn P words Kc hG char ≫ (((Fintype.card G.Γ : ℕ) : ℂ) • Z) ≫
          stateStrandOut P words Kc hG char := fun Z => smul_conj_comp _ _ _ _
  refine (hmove _).trans ?_
  refine (congrArg (fun t => stateStrandIn P words Kc hG char ≫ t ≫ stateStrandOut P words Kc hG char)
    (stateNeutral_projMul_adjoint_smul (G := G) ((Fintype.card G.Γ : ℕ) : ℂ))).trans ?_
  refine (congrArg (fun t => stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map t) ≫
    stateStrandOut P words Kc hG char) (G.coisometry 1 1)).trans ?_
  exact congrArg (fun g => stateStrandIn P words Kc hG char ≫ (pIχ).map ((toExtComponent χ).map
    ((G.grades.projection g).app ((toComponent χ).obj Kc.openedStrand))) ≫ stateStrandOut P words Kc hG char)
    (mul_one 1)

end NeutralProduct

end SymPlGH.Evaluation.Ordinary.Palette
