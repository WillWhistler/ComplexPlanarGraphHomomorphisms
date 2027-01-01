module

public import SymPlGH.Evaluation.Symmetric.ExtrasHalfBraiding

/-!
# The neutral objects of the palette are central in the palette with the extras

See Lemma 17.16 (the indicated central functor from `ℰ`). An
object `P` of the palette of a unit component whose projection has total grade one is, after the
inclusion of palettes, a central object of the palette with the extras: its half-braiding past a
projection `(Z, q)` with the extras is the corner `(X ◁ q) ≫ c` of the passage `cQ₂` of
ExtrasHalfBraiding (`extrasHalfBraiding`). It is unitary, and maps of the palette between such
objects commute with the half-braidings (`extrasCentralMap`).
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
attribute [local instance] paletteProjectionMonoidal palette₂ProjectionMonoidal
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive

variable {χ : K.ComponentDatum}

/-! ### Passer naturality of the passage -/

section PasserMap

variable {X X' : K.Component χ} {p : X ⟶ X} {p' : X' ⟶ X'} {g : X ⟶ X'}

/-- The passage past an idempotent absorbs an arrow fixed by the idempotents on both sides, so it
    is natural in the projected object. -/
theorem passQ₂_map (hg : p ≫ g = g) (hg' : g ≫ p' = g) (V : K.Component χ) :
    ((toExtComponent χ).map g ▷ (toExtComponent χ).obj V) ≫ passQ₂ p' V =
      passQ₂ p V ≫ ((toExtComponent χ).obj V ◁ (toExtComponent χ).map g) := by
  have L : ((toExtComponent χ).map g ▷ (toExtComponent χ).obj V) ≫ passQ₂ p' V =
      braidQ₂ X V ≫ ((toExtComponent χ).obj V ◁ (toExtComponent χ).map g) := by
    rw [passQ₂_def, ← comp_whiskerRight_assoc, ← Functor.map_comp, hg', braidQ₂_natural_left]
  have R : passQ₂ p V ≫ ((toExtComponent χ).obj V ◁ (toExtComponent χ).map g) =
      braidQ₂ X V ≫ ((toExtComponent χ).obj V ◁ (toExtComponent χ).map g) := by
    rw [passQ₂_def, Category.assoc, ← braidQ₂_natural_left, ← comp_whiskerRight_assoc,
      ← Functor.map_comp, hg, braidQ₂_natural_left]
  exact L.trans R.symm

/-- The crossing past an idempotent is natural for arrows fixed by the idempotents on both sides. -/
theorem cQ₂_map (hg : p ≫ g = g) (hg' : g ≫ p' = g) (Y : χ.ext.Ambient) :
    ((toExtComponent χ).map g ▷ objQ₂ Y) ≫ cQ₂ p' Y = cQ₂ p Y ≫ (objQ₂ Y ◁ (toExtComponent χ).map g) := by
  unfold cQ₂
  rw [← whisker_exchange_assoc, reassoc_of% (passQ₂_map hg hg' (wQ K χ Y.obj.X.word))]
  simp only [Category.assoc]
  rw [whisker_exchange]

end PasserMap

/-! ### The passage of a tensor product and of the unit -/

section PasserTensor

variable {X X' : K.Component χ} (p : X ⟶ X) (p' : X' ⟶ X')

/-- The left tensor of two passages past idempotents is the passage past their tensor product. -/
theorem passQ₂_tensor_left (V : K.Component χ) :
    leftTensorPassageHom (passQ₂ p V) (passQ₂ p' V) = passQ₂ (p ⊗ₘ p') V :=
  (leftTensorPassageHom_proj _ _ _ _).trans
    (congrArg₂ projPassage (toExtComponent_tensorHom χ p p').symm (braidQ₂_tensor_left X X' V).symm)

variable (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G)
  (hp : p ≫ (G.grades.projection 1).app X = p) (hidem : p ≫ p = p)
  (hadj : (K.componentDagger χ).adjoint p = p)
  (hp' : p' ≫ (G.grades.projection 1).app X' = p') (hidem' : p' ≫ p' = p')
  (hadj' : (K.componentDagger χ).adjoint p' = p')

include hZ hp hidem hadj hp' hidem' hadj' in
/-- **The passage of a tensor product is the hexagon of the passages.** -/
theorem cQ₂_tensor_left (Y : χ.ext.Ambient) :
    leftTensorPassageHom (cQ₂ p Y) (cQ₂ p' Y) = cQ₂ (p ⊗ₘ p') Y := by
  have h1 := cQ₂_natural G p hZ hp hidem hadj (Y' := extWord Φ χ.ext.E χ.ext.t Y.obj.X.word) (toWordQ₂ Y)
  have h2 := cQ₂_natural G p' hZ hp' hidem' hadj' (Y' := extWord Φ χ.ext.E χ.ext.t Y.obj.X.word)
    (toWordQ₂ Y)
  have h3 := passesHom_leftTensor h1 h2
  have e1 : leftTensorPassageHom (cQ₂ p (extWord Φ χ.ext.E χ.ext.t Y.obj.X.word))
      (cQ₂ p' (extWord Φ χ.ext.E χ.ext.t Y.obj.X.word)) =
      leftTensorPassageHom (passQ₂ p (wQ K χ Y.obj.X.word)) (passQ₂ p' (wQ K χ Y.obj.X.word)) := by
    rw [cQ₂_word, cQ₂_word]
    rfl
  rw [e1, passQ₂_tensor_left p p' (wQ K χ Y.obj.X.word)] at h3
  exact cQ₂_unique (p ⊗ₘ p') h3 rfl

end PasserTensor

/-- The passage past the identity of the unit is the composite of unitors. -/
theorem passQ₂_unit (V : K.Component χ) :
    passQ₂ (𝟙 (𝟙_ (K.Component χ))) V = (λ_ ((toExtComponent χ).obj V)).hom ≫
      (ρ_ ((toExtComponent χ).obj V)).inv := by
  rw [passQ₂_def, CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]
  exact toExtComponent_braiding_unit χ V

/-- **The passage of the unit is the composite of the unitors.** -/
theorem cQ₂_unit (Y : χ.ext.Ambient) :
    cQ₂ (𝟙 (𝟙_ (K.Component χ))) Y = (λ_ (objQ₂ Y)).hom ≫ (ρ_ (objQ₂ Y)).inv := by
  have h3 := passesHom_unit (C := Component₂ χ) (toWordQ₂ Y)
  have e2 := (passQ₂_unit (wQ K χ Y.obj.X.word)).symm
  exact (cQ₂_unique (𝟙 (𝟙_ (K.Component χ))) h3 e2).symm

/-! ### The half-braiding at a projection with the extras -/

/-- The range with the extras underlying an object of the palette with the extras. -/
abbrev ambU (U : UnitPalette₂ χ) : χ.ext.Ambient :=
  CategoryTheory.Quotient.as (C := χ.ext.Opened₂) U.obj.X

variable (G : K.OpenedGrades χ) (hZ : ZeroGradePasses χ G) (P : UnitPalette χ)
  (hP : P.obj.p ≫ (G.grades.projection 1).app P.obj.X = P.obj.p)

/-- The corner of the passage of `P` past a projection with the extras. -/
def hbQ₂ (U : UnitPalette₂ χ) :
    (toExtComponent χ).obj P.obj.X ⊗ U.obj.X ⟶ U.obj.X ⊗ (toExtComponent χ).obj P.obj.X :=
  ((toExtComponent χ).obj P.obj.X ◁ U.obj.p) ≫ cQ₂ P.obj.p (ambU U)

include hZ hP in
/-- The half-braiding of a neutral object passes each object of the palette. -/
theorem hbQ₂_pass (U : UnitPalette₂ χ) :
    PassesHom _ (cQ₂ P.obj.p (ambU U)) (cQ₂ P.obj.p (ambU U)) U.obj.p :=
  cQ₂_natural G P.obj.p hZ hP P.obj.idem P.property (Y := ambU U) (Y' := ambU U) U.obj.p

include hZ hP in
/-- The half-braiding of the palette object commutes with the projections on both sides. -/
theorem hbQ₂_comm (U : UnitPalette₂ χ) :
    ((toExtComponent χ).map P.obj.p ⊗ₘ U.obj.p) ≫ hbQ₂ P U ≫
      (U.obj.p ⊗ₘ (toExtComponent χ).map P.obj.p) = hbQ₂ P U :=
  corner_comm U.obj.idem (cQ₂_absorb_left P.obj.p P.obj.idem _) (cQ₂_absorb_right P.obj.p P.obj.idem _)
    (hbQ₂_pass G hZ P hP U)

/-- The half-braiding of `P` past a projection with the extras, as a map of the palette with the
extras. -/
def hbHom (U : UnitPalette₂ χ) :
    (paletteInclusion χ).obj P ⊗ U ⟶ U ⊗ (paletteInclusion χ).obj P :=
  ObjectProperty.homMk ⟨hbQ₂ P U, hbQ₂_comm G hZ P hP U⟩

/-- **The half-braiding of `P` past a projection with the extras.** -/
def hbIso (U : UnitPalette₂ χ) :
    (paletteInclusion χ).obj P ⊗ U ≅ U ⊗ (paletteInclusion χ).obj P where
  hom := hbHom G hZ P hP U
  inv := (paletteDagger₂ χ).adjoint (hbHom G hZ P hP U)
  hom_inv_id := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _
    (corner_hom_adjoint (component₂Dagger χ) U.obj.idem U.property
      (cQ₂_comp_adjoint G P.obj.p hZ hP P.obj.idem P.property (ambU U))))
  inv_hom_id := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _
    (corner_adjoint_hom (component₂Dagger χ) U.obj.idem U.property
      (adjoint_comp_cQ₂ G P.obj.p hZ hP P.obj.idem P.property (ambU U)) (hbQ₂_pass G hZ P hP U)))

/-- The half-braiding isomorphisms are unitary. -/
theorem hbIso_unitary (U : UnitPalette₂ χ) :
    (paletteDagger₂ χ).adjoint (hbIso G hZ P hP U).hom = (hbIso G hZ P hP U).inv := rfl

set_option maxHeartbeats 400000 in
/-- **The half-braiding of a palette object of total grade one past the palette with the
extras.** -/
def extrasHalfBraiding : HalfBraiding ((paletteInclusion χ).obj P) where
  β := hbIso G hZ P hP
  monoidal U U' := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (by
    have h := corner_monoidal_full U.obj.idem U'.obj.idem (cQ₂_absorb_left P.obj.p P.obj.idem _)
      (cQ₂_absorb_right P.obj.p P.obj.idem _) (hbQ₂_pass G hZ P hP U)
      (cQ₂_absorb_right P.obj.p P.obj.idem _) (hbQ₂_pass G hZ P hP U')
    exact (congrArg (fun k => ((toExtComponent χ).obj P.obj.X ◁ (U.obj.p ⊗ₘ U'.obj.p)) ≫ k)
      (cQ₂_tensor G P.obj.p hZ hP P.obj.idem P.property (ambU U) (ambU U'))).trans h))
  naturality {U U'} f := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _
    (corner_natural (cQ₂_absorb_left P.obj.p P.obj.idem _) (cQ₂_absorb_right P.obj.p P.obj.idem _)
      (hbQ₂_pass G hZ P hP U) (Karoubi.comp_p f.hom) (Karoubi.p_comp f.hom)
      (cQ₂_natural G P.obj.p hZ hP P.obj.idem P.property (Y := ambU U) (Y' := ambU U') f.hom.f)))

/-- **A palette object of total grade one as a central object of the palette with the
extras.** -/
def extrasCentral : Center (UnitPalette₂ χ) :=
  ⟨(paletteInclusion χ).obj P, extrasHalfBraiding G hZ P hP⟩

variable {P} {P' : UnitPalette χ} (hP' : P'.obj.p ≫ (G.grades.projection 1).app P'.obj.X = P'.obj.p)

/-- **Maps of the palette commute with the half-braidings.** -/
def extrasCentralMap (g : P ⟶ P') : extrasCentral G hZ P hP ⟶ extrasCentral G hZ P' hP' where
  f := (paletteInclusion χ).map g
  comm U := ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _
    (corner_map (hbQ₂_pass G hZ P hP U)
      (cQ₂_map (Karoubi.p_comp g.hom) (Karoubi.comp_p g.hom) (ambU U))))

/-- The underlying map of the central map of a palette map is its inclusion. -/
theorem extrasCentralMap_f (g : P ⟶ P') :
    (extrasCentralMap G hZ hP hP' g).f = (paletteInclusion χ).map g := rfl

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
