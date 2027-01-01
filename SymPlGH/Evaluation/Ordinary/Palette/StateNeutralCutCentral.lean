module

public import SymPlGH.Evaluation.Symmetric.ExtrasInclusionCentral
public import SymPlGH.Evaluation.Symmetric.ExtrasTransparency
public import SymPlGH.Evaluation.Symmetric.ReadingCutHalfBraiding
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralSector
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutCentreFactors


/-!
# The product and the unit of the neutral part are central for the half-braidings by the extras

Lemmas 17.16 and 17.19 (the central functor from the zero-grade part). The unit comparison of the
inclusion of palettes is a morphism of the centre from the unit to the half-braiding by the extras of the unit
(`paletteInclusion_unit_central`). On the neutral part of the strand, the read product and the read unit restricted
along the neutral sector are the included product `P₁ μ (P₁ ⊗ P₁)` and unit `P₁ η` of the neutral part, through the
comparisons of the inclusion of palettes (`stateNeutralSector_mulReadA`, `stateNeutralSector_unitReadA`); these are
maps of the palette between objects of total grade one, so they commute with the half-braidings by the extras
(`stateNeutralMul_central`, `stateNeutralUnit_central`). At the pointed cut category they give the centrality of the
read product and unit restricted along the image of the neutral sector (`stateCut_image_mul_central`,
`stateCut_image_unit_central`).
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
  (h1 : (𝟙_ (UnitPalette χ)).obj.p ≫ (G.grades.projection 1).app (𝟙_ (UnitPalette χ)).obj.X =
    (𝟙_ (UnitPalette χ)).obj.p)

set_option maxHeartbeats 400000 in
/-- **The unit comparison of the inclusion of palettes is central**: from the unit to the half-braiding by the extras
of the unit. -/
theorem paletteInclusion_unit_central (U : UnitPalette₂ χ) :
    (Functor.LaxMonoidal.ε (paletteInclusion χ) ▷ U) ≫
        ((extrasHalfBraiding G hZ (𝟙_ (UnitPalette χ)) h1).β U).hom =
      ((𝟙_ (Center (UnitPalette₂ χ))).2.β U).hom ≫ (U ◁ Functor.LaxMonoidal.ε (paletteInclusion χ)) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change ((Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f ⊗ₘ U.obj.p) ≫
      hbQ₂ (𝟙_ (UnitPalette χ)) U =
    (((𝟙 (𝟙_ (Component₂ χ)) ⊗ₘ U.obj.p) ≫ (λ_ U.obj.X).hom) ≫ (U.obj.p ≫ (ρ_ U.obj.X).inv)) ≫
      (U.obj.p ⊗ₘ (Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f)
  rw [paletteInclusion_ε_f]
  unfold hbQ₂
  have key := corner_unit (C := Component₂ χ) (Z := objQ₂ (ambU U)) (q := U.obj.p) U.obj.idem
  rw [← cQ₂_unit (ambU U)] at key
  simp only [Category.assoc]
  exact key

/-- The half-braiding by the extras is the passage past the palette, for any proof of total grade one. -/
theorem extrasHalfBraiding_β_hom (X : UnitPalette χ)
    (h h' : X.obj.p ≫ (G.grades.projection 1).app X.obj.X = X.obj.p) (U : UnitPalette₂ χ) :
    ((extrasHalfBraiding G hZ X h).β U).hom = (hbIso G hZ X h' U).hom :=
  rfl

end SymPlGH.Evaluation.Symmetric.CodeOpeningData

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

/-- **A product restricted through an identification and its inverse**: with `o ≫ n = 1`,
`((i o) ⊗ (i o)) ((n ⊗ n) c o) (n j) = (i ⊗ i) c j`. -/
theorem conj_restrict_mul {C : Type*} [Category C] [MonoidalCategory C] {X S W Y : C} (i : X ⟶ S) (o : S ⟶ W)
    (n : W ⟶ S) (hon : o ≫ n = 𝟙 S) (c : S ⊗ S ⟶ S) (j : S ⟶ Y) :
    ((i ≫ o) ⊗ₘ (i ≫ o)) ≫ ((n ⊗ₘ n) ≫ c ≫ o) ≫ (n ≫ j) = (i ⊗ₘ i) ≫ c ≫ j := by
  have h2 : (o ⊗ₘ o) ≫ (n ⊗ₘ n) = 𝟙 _ := by rw [tensorHom_comp_tensorHom, hon, id_tensorHom_id]
  simp only [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% h2, reassoc_of% hon]

/-- **A map followed by an identification and its inverse**: with `o ≫ n = 1`, `(a o) (n j) = a j`. -/
theorem conj_restrict_unit {C : Type*} [Category C] {I S W Y : C} (a : I ⟶ S) (o : S ⟶ W) (n : W ⟶ S)
    (hon : o ≫ n = 𝟙 S) (j : S ⟶ Y) : (a ≫ o) ≫ (n ≫ j) = a ≫ j := by
  simp only [Category.assoc, reassoc_of% hon]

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

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "χ" => stateDatum P words Kc hG char

set_option quotPrecheck false in
local notation "pIχ" => projectionIncl (component₂Dagger (stateDatum P words Kc hG char))

variable (G : Kc.OpenedGrades (stateDatum P words Kc hG char))
  [RigidCategory (UnitPalette (stateDatum P words Kc hG char))]
  [IsIdempotentComplete (UnitPalette (stateDatum P words Kc hG char))]

variable (hsa : (Kc.componentDagger (stateDatum P words Kc hG char)).adjoint ((G.grades.projection 1).app
      ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)) =
    (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand))

set_option quotPrecheck false in
local notation "Sχ" => (toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand

set_option quotPrecheck false in
local notation "P₁" =>
  (G.grades.projection 1).app ((toComponent (stateDatum P words Kc hG char)).obj Kc.openedStrand)

/-! ## The product and the unit of the neutral part in the palette -/

/-- **The product of the neutral part** (Lemma 17.19): the product of the strand of the unit component cut down by the
neutral grade projector on its three legs, `P₁ μ (P₁ ⊗ P₁)`, a map of the palette. -/
def stateNeutralPartMul :
    stateNeutralObj P words Kc hG char G hsa ⊗ stateNeutralObj P words Kc hG char G hsa ⟶
      stateNeutralObj P words Kc hG char G hsa :=
  ObjectProperty.homMk
    ⟨(P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁, by
      change (P₁ ⊗ₘ P₁) ≫ ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁) ≫ P₁ =
        (P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁
      rw [Category.assoc, Category.assoc, G.grades.idempotent, tensorHom_comp_tensorHom_assoc,
        G.grades.idempotent]⟩

/-- **The unit of the neutral part** (Lemma 17.19): the unit of the strand of the unit component followed by the neutral
grade projector, a map of the palette. -/
def stateNeutralPartUnit : 𝟙_ (UnitPalette χ) ⟶ stateNeutralObj P words Kc hG char G hsa :=
  ObjectProperty.homMk
    ⟨componentUnitA P words Kc hG char G ≫ P₁, by
      change 𝟙 _ ≫ (componentUnitA P words Kc hG char G ≫ P₁) ≫ P₁ = componentUnitA P words Kc hG char G ≫ P₁
      rw [Category.id_comp, Category.assoc, G.grades.idempotent]⟩

set_option maxHeartbeats 1000000 in
/-- **The included neutral part carries the product of the strand to its own product**: the inclusions of the neutral
part, the included product of the strand and the adjoint inclusion compose to the included product of the neutral
part, through the tensor comparison of the inclusion of palettes. -/
theorem stateNeutralIncl₂_mulIncl :
    (stateNeutralIncl₂ hsa ⊗ₘ stateNeutralIncl₂ hsa) ≫
        (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ) ≫
          (pIχ).map ((toExtComponent χ).map (componentMulA P words Kc hG char G))) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) =
      Functor.LaxMonoidal.μ (paletteInclusion χ) (stateNeutralObj P words Kc hG char G hsa)
          (stateNeutralObj P words Kc hG char G hsa) ≫
        (paletteInclusion χ).map (stateNeutralPartMul P words Kc hG char G hsa) := by
  have hc : ∀ {X Y Z : UnitPalette₂ χ} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom.f = f.hom.f ≫ g.hom.f :=
    fun _ _ => rfl
  have ht : ∀ {X Y X' Y' : UnitPalette₂ χ} (f : X ⟶ Y) (g : X' ⟶ Y'), (f ⊗ₘ g).hom.f = f.hom.f ⊗ₘ g.hom.f :=
    fun _ _ => rfl
  have hpI : ∀ {X Y : Component₂ χ} (g : X ⟶ Y), ((pIχ).map g).hom.f = g := fun _ => rfl
  have hi : (stateNeutralIncl₂ hsa).hom.f = (toExtComponent χ).map P₁ := rfl
  have hadj : ((paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa)).hom.f =
      (component₂Dagger χ).adjoint ((toExtComponent χ).map P₁) := rfl
  have hmap : ((paletteInclusion χ).map (stateNeutralPartMul P words Kc hG char G hsa)).hom.f =
      (toExtComponent χ).map ((P₁ ⊗ₘ P₁) ≫ componentMulA P words Kc hG char G ≫ P₁) := rfl
  have hμ : (Functor.LaxMonoidal.μ pIχ ((toExtComponent χ).obj Sχ) ((toExtComponent χ).obj Sχ)).hom.f = 𝟙 _ := by
    change (IdempotentCompletion.includeTensorIso _ _).hom.f = _
    exact IdempotentCompletion.includeTensorIso_hom_f _ _
  have hE : (Functor.LaxMonoidal.μ (paletteInclusion χ) (stateNeutralObj P words Kc hG char G hsa)
      (stateNeutralObj P words Kc hG char G hsa)).hom.f =
      (toExtComponent χ).map P₁ ⊗ₘ (toExtComponent χ).map P₁ :=
    paletteInclusion_μ_f _ _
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
/-- **The included neutral part carries the unit of the strand to its own unit**, through the unit comparison of the
inclusion of palettes. -/
theorem stateNeutralIncl₂_unitIncl :
    (Functor.LaxMonoidal.ε pIχ ≫ (pIχ).map ((toExtComponent χ).map (componentUnitA P words Kc hG char G))) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa) =
      Functor.LaxMonoidal.ε (paletteInclusion χ) ≫
        (paletteInclusion χ).map (stateNeutralPartUnit P words Kc hG char G hsa) := by
  have hc : ∀ {X Y Z : UnitPalette₂ χ} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).hom.f = f.hom.f ≫ g.hom.f :=
    fun _ _ => rfl
  have hpI : ∀ {X Y : Component₂ χ} (g : X ⟶ Y), ((pIχ).map g).hom.f = g := fun _ => rfl
  have hadj : ((paletteDagger₂ χ).adjoint (stateNeutralIncl₂ hsa)).hom.f =
      (component₂Dagger χ).adjoint ((toExtComponent χ).map P₁) := rfl
  have hmap : ((paletteInclusion χ).map (stateNeutralPartUnit P words Kc hG char G hsa)).hom.f =
      (toExtComponent χ).map (componentUnitA P words Kc hG char G ≫ P₁) := rfl
  have hε : (Functor.LaxMonoidal.ε pIχ).hom.f = 𝟙 _ := rfl
  have hE : (Functor.LaxMonoidal.ε (paletteInclusion χ)).hom.f = 𝟙 _ := paletteInclusion_ε_f
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  simp only [hc, hadj, hmap, hε, hE, Category.assoc, Functor.map_comp]
  rw [← toExtComponent_adjoint, hsa]
  erw [hpI]
  rfl

set_option maxHeartbeats 400000 in
/-- **The read product restricted along the neutral sector** is the included product of the neutral part, through the
tensor comparison of the inclusion of palettes. -/
theorem stateNeutralSector_mulReadA :
    (stateNeutralSector P words Kc hG char D₁ G hsa ⊗ₘ stateNeutralSector P words Kc hG char D₁ G hsa) ≫
        mulReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) =
      Functor.LaxMonoidal.μ (paletteInclusion χ) (stateNeutralObj P words Kc hG char G hsa)
          (stateNeutralObj P words Kc hG char G hsa) ≫
        (paletteInclusion χ).map (stateNeutralPartMul P words Kc hG char G hsa) := by
  have hm := stateNeutralIncl₂_mulIncl P words Kc hG char G hsa
  rw [stateNeutralSector_adjoint, statePalette_mulReadA P words Kc hG char D₁ G, stateNeutralSector]
  exact (conj_restrict_mul _ _ _ (stateStrandOut_comp_in P words Kc hG char) _ _).trans hm

set_option maxHeartbeats 400000 in
/-- **The read unit restricted along the neutral sector** is the included unit of the neutral part, through the unit
comparison of the inclusion of palettes. -/
theorem stateNeutralSector_unitReadA :
    unitReadA P words (statePaletteReading P words Kc hG char D₁) ≫
        (paletteDagger₂ χ).adjoint (stateNeutralSector P words Kc hG char D₁ G hsa) =
      Functor.LaxMonoidal.ε (paletteInclusion χ) ≫
        (paletteInclusion χ).map (stateNeutralPartUnit P words Kc hG char G hsa) := by
  have hu := stateNeutralIncl₂_unitIncl P words Kc hG char G hsa
  rw [stateNeutralSector_adjoint, statePalette_unitReadA P words Kc hG char D₁ G]
  exact (conj_restrict_unit _ _ _ (stateStrandOut_comp_in P words Kc hG char) _).trans hu

variable (hZ : CodeOpeningData.ZeroGradePasses (stateDatum P words Kc hG char) G)

set_option hygiene false in
local notation "bX" => CodeOpeningData.extrasHalfBraiding G hZ (stateNeutralObj P words Kc hG char G hsa)
  (CodeOpeningData.extras_grade_of_homogeneous G (stateNeutralObj_homogeneous hsa))

set_option maxHeartbeats 400000 in
/-- **The included product of the neutral part is central** for the half-braidings by the extras. -/
theorem stateNeutralMul_central :
    CentralHom (tensorHB (bX) (bX)) (bX)
      (Functor.LaxMonoidal.μ (paletteInclusion χ) (stateNeutralObj P words Kc hG char G hsa)
          (stateNeutralObj P words Kc hG char G hsa) ≫
        (paletteInclusion χ).map (stateNeutralPartMul P words Kc hG char G hsa)) := by
  have hX := CodeOpeningData.extras_grade_of_homogeneous G (stateNeutralObj_homogeneous hsa)
  have hXX : (stateNeutralObj P words Kc hG char G hsa ⊗ stateNeutralObj P words Kc hG char G hsa).obj.p ≫
      (G.grades.projection 1).app
        (stateNeutralObj P words Kc hG char G hsa ⊗ stateNeutralObj P words Kc hG char G hsa).obj.X =
      (stateNeutralObj P words Kc hG char G hsa ⊗ stateNeutralObj P words Kc hG char G hsa).obj.p := by
    have h := G.paletteGrades.tensor_homogeneous (stateNeutralObj_homogeneous hsa) (stateNeutralObj_homogeneous hsa)
    rw [mul_one] at h
    exact CodeOpeningData.extras_grade_of_homogeneous G h
  exact CentralHom.comp (fun U => CodeOpeningData.paletteInclusion_μ_central G hZ hX hX hXX U)
    (fun U => (CodeOpeningData.extrasCentralMap G hZ hXX hX (stateNeutralPartMul P words Kc hG char G hsa)).comm U)

set_option maxHeartbeats 400000 in
/-- **The included unit of the neutral part is central** from the unit to the half-braiding by the extras. -/
theorem stateNeutralUnit_central :
    CentralHom unitHB (bX)
      (Functor.LaxMonoidal.ε (paletteInclusion χ) ≫
        (paletteInclusion χ).map (stateNeutralPartUnit P words Kc hG char G hsa)) := by
  have hX := CodeOpeningData.extras_grade_of_homogeneous G (stateNeutralObj_homogeneous hsa)
  have h1 := CodeOpeningData.extras_grade_of_homogeneous G G.paletteGrades.unit
  exact CentralHom.comp (fun U => CodeOpeningData.paletteInclusion_unit_central G hZ h1 U)
    (fun U => (CodeOpeningData.extrasCentralMap G hZ h1 hX (stateNeutralPartUnit P words Kc hG char G hsa)).comm U)

/-- The half-braiding by the extras of a palette object of grade one. -/
abbrev neutralExtrasHB (X : UnitPalette χ) (hX : G.paletteGrades.Homogeneous X 1) :
    HalfBraiding ((paletteInclusion χ).obj X) :=
  CodeOpeningData.extrasHalfBraiding G hZ X (CodeOpeningData.extras_grade_of_homogeneous G hX)

end SymPlGH.Evaluation.Ordinary.Palette
