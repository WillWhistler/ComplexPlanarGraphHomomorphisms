module

public import SymPlGH.Evaluation.Symmetric.ExtrasPassage

/-!
# The passage of a projected object past every object with the extras

See Lemma 17.16 (the indicated central functor from `ℰ`) and Section
17. Every object `Z` of the component with the extras
is a retract of the word of its idempotent (`toWordQ₂`, `fromWordQ₂`). An object `X` of a unit
component, compressed by a self-adjoint idempotent `p` of total grade one, passes `Z` by the
passage past that word cut down by the retraction (`cQ₂`). Since `X` compressed by `p` passes
every map between readings of a unit component (`passedQ₂_all`), this passage is natural
(`cQ₂_natural`), a partial isometry onto the compressions by `p` (`cQ₂_comp_adjoint`,
`adjoint_comp_cQ₂`), monoidal (`cQ₂_tensor`), and on the reading of an object of the unit
component it is the compressed braiding (`cQ₂_reading`).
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
attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq
attribute [local instance] to_ext_component_additive

variable {χ : K.ComponentDatum}

/-! ### The retraction of an object with the extras onto its word -/

/-- The object of the component with the extras of a range with the extras. -/
abbrev objQ₂ (Y : χ.ext.Ambient) : Component₂ χ := (toComponent₂ χ).obj Y

/-- The retraction of a range with the extras onto the word of its idempotent, on the component
with the extras. -/
def toWordQ₂ (Y : χ.ext.Ambient) : objQ₂ Y ⟶ (toExtComponent χ).obj (wQ K χ Y.obj.X.word) :=
  inComponent₂ χ (toExtWord Φ χ.ext.E χ.ext.t Y)

/-- The section of the retraction onto the word. -/
def fromWordQ₂ (Y : χ.ext.Ambient) : (toExtComponent χ).obj (wQ K χ Y.obj.X.word) ⟶ objQ₂ Y :=
  inComponent₂ χ (fromExtWord Φ χ.ext.E χ.ext.t Y)

/-- The map to the word followed by the map back is the identity. -/
@[reassoc]
theorem toWordQ₂_fromWordQ₂ (Y : χ.ext.Ambient) : toWordQ₂ Y ≫ fromWordQ₂ Y = 𝟙 (objQ₂ Y) :=
  (inComponent₂_comp _ _).symm.trans ((congrArg (inComponent₂ χ)
    (toExtWord_fromExtWord Φ χ.ext.E χ.ext.t Y)).trans (inComponent₂_id _))

/-- The second component inclusion commutes with adjoints. -/
theorem inComponent₂_adjoint {Y Y' : χ.ext.Ambient} (f : Y ⟶ Y') :
    (component₂Dagger χ).adjoint (inComponent₂ χ f) =
      inComponent₂ χ ((extRangeDagger (extendAlphabet F₁ χ.ext.E χ.ext.t)).adjoint f) :=
  (toComponent₂_map_adjoint χ _).symm.trans
    (congrArg (toComponent₂ χ).map (χ.ext.daggerFibre'.daggerOpened_source _))

/-- The adjoint of the map to the word is the map back. -/
theorem adjoint_toWordQ₂ (Y : χ.ext.Ambient) :
    (component₂Dagger χ).adjoint (toWordQ₂ Y) = fromWordQ₂ Y :=
  (inComponent₂_adjoint _).trans (congrArg (inComponent₂ χ) (adjoint_toExtWord Φ χ.ext.E χ.ext.t Y))

/-- The adjoint of the arrow from the word reading is the arrow to the word reading. -/
theorem adjoint_fromWordQ₂ (Y : χ.ext.Ambient) :
    (component₂Dagger χ).adjoint (fromWordQ₂ Y) = toWordQ₂ Y :=
  (inComponent₂_adjoint _).trans (congrArg (inComponent₂ χ) (adjoint_fromExtWord Φ χ.ext.E χ.ext.t Y))

set_option maxHeartbeats 1000000 in
/-- Passing to the second component preserves tensor products. -/
theorem inComponent₂_tensor {Y Y' Z Z' : χ.ext.Ambient} (f : Y ⟶ Y') (g : Z ⟶ Z') :
    inComponent₂ χ (f ⊗ₘ g) = inComponent₂ χ f ⊗ₘ inComponent₂ χ g := by
  unfold inComponent₂
  erw [CategoryTheory.Quotient.quotient_map_tensorHom]
  have h2 : (CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map (f ⊗ₘ g) =
      tensorArrow χ.ext.J' ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map f)
        ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map g) :=
    (tensorArrow_source χ.ext.J' _ _).symm
  exact congrArg (toComponent₂ χ).map h2

/-- The arrow to the word reading of a tensor product is the tensor product of the arrows. -/
theorem toWordQ₂_tensor (Y Y' : χ.ext.Ambient) :
    toWordQ₂ (Y ⊗ Y') = toWordQ₂ Y ⊗ₘ toWordQ₂ Y' :=
  (congrArg (inComponent₂ χ) (toExtWord_tensor Φ χ.ext.E χ.ext.t Y Y')).trans (inComponent₂_tensor _ _)

/-- The arrow to the word reading of an included range is the image of its arrow to the word. -/
theorem toWordQ₂_reading (Y : K.Component χ) :
    toWordQ₂ ((rangeInclusion χ.ext.E χ.ext.t Φ).obj (rangeOf Y)) =
      (toExtComponent χ).map (toWordQ Y) :=
  (congrArg (inComponent₂ χ) (toExtWord_incl Φ χ.ext.E χ.ext.t (rangeOf Y))).trans
    (toExtComponent_inComponent (toStrict Φ (rangeOf Y))).symm

/-- The arrow from the word reading of an included range is the image of its arrow from the word. -/
theorem fromWordQ₂_reading (Y : K.Component χ) :
    fromWordQ₂ ((rangeInclusion χ.ext.E χ.ext.t Φ).obj (rangeOf Y)) =
      (toExtComponent χ).map (fromWordQ Y) :=
  (congrArg (inComponent₂ χ) (fromExtWord_incl Φ χ.ext.E χ.ext.t (rangeOf Y))).trans
    (toExtComponent_inComponent (fromStrict Φ (rangeOf Y))).symm

/-! ### The passage past every object with the extras -/

section Passage

variable (G : K.OpenedGrades χ) {X : K.Component χ} (p : X ⟶ X)

/-- **The passage of `X`, compressed by `p`, past an object with the extras**: the compressed
passage past the word of its idempotent, cut down by the retraction. -/
def cQ₂ (Y : χ.ext.Ambient) :
    (toExtComponent χ).obj X ⊗ objQ₂ Y ⟶ objQ₂ Y ⊗ (toExtComponent χ).obj X :=
  ((toExtComponent χ).obj X ◁ toWordQ₂ Y) ≫ passQ₂ p (wQ K χ Y.obj.X.word) ≫
    (fromWordQ₂ Y ▷ (toExtComponent χ).obj X)

/-- On the reading of an object of a unit component, the passage is the compressed braiding. -/
theorem cQ₂_reading (Y : K.Component χ) :
    cQ₂ p ((rangeInclusion χ.ext.E χ.ext.t Φ).obj (rangeOf Y)) = passQ₂ p Y := by
  have h := passedQ₂_map p (toWordQ Y)
  unfold PassedQ₂ PassesHom at h
  have e : (toExtComponent χ).map (toWordQ Y) ≫ (toExtComponent χ).map (fromWordQ Y) = 𝟙 _ :=
    ((toExtComponent χ).map_comp _ _).symm.trans
      ((congrArg (toExtComponent χ).map (toWordQ_fromWordQ Y)).trans ((toExtComponent χ).map_id _))
  have s1 : cQ₂ p ((rangeInclusion χ.ext.E χ.ext.t Φ).obj (rangeOf Y)) =
      ((toExtComponent χ).obj X ◁ (toExtComponent χ).map (toWordQ Y)) ≫
        passQ₂ p (wQ K χ (rangeOf Y).obj.X.word) ≫
          ((toExtComponent χ).map (fromWordQ Y) ▷ (toExtComponent χ).obj X) := by
    unfold cQ₂
    rw [toWordQ₂_reading, fromWordQ₂_reading]
    rfl
  rw [s1, reassoc_of% h, ← comp_whiskerRight, e, id_whiskerRight, Category.comp_id]

/-- On a strand word, the passage is the compressed braiding. -/
theorem cQ₂_word (W : Word Unit) :
    cQ₂ p (extWord Φ χ.ext.E χ.ext.t W) = passQ₂ p (wQ K χ W) :=
  cQ₂_reading p (wQ K χ W)

/-- For an idempotent, the passage past it of a tensor product is the tensor product of the
    passages. -/
theorem passQ₂_tensor (hidem : p ≫ p = p) (Y Y' : K.Component χ) :
    tensorPassageHom _ (passQ₂ p Y) (passQ₂ p Y') = passQ₂ p (Y ⊗ Y') :=
  (tensorPassageHom_proj _ (toExt_idem p hidem) (passQ₂_commute p Y)).trans
    (congrArg _ (braidQ₂_tensor_right X Y Y').symm)

variable (hZ : ZeroGradePasses χ G) (hp : p ≫ (G.grades.projection 1).app X = p)
  (hidem : p ≫ p = p) (hadj : (K.componentDagger χ).adjoint p = p)

include hidem in
/-- The passage past an idempotent absorbs the idempotent on the left. -/
@[reassoc]
theorem passQ₂_absorb_left (Y : K.Component χ) :
    ((toExtComponent χ).map p ▷ (toExtComponent χ).obj Y) ≫ passQ₂ p Y = passQ₂ p Y :=
  projPassage_absorb_left _ (toExt_idem p hidem) _

include hidem in
/-- The passage past an idempotent absorbs the idempotent on the right. -/
@[reassoc]
theorem passQ₂_absorb_right (Y : K.Component χ) :
    passQ₂ p Y ≫ ((toExtComponent χ).obj Y ◁ (toExtComponent χ).map p) = passQ₂ p Y :=
  projPassage_absorb_right _ (toExt_idem p hidem) (passQ₂_commute p Y)

include hadj in
/-- The adjoint of the passage past an idempotent is the corresponding inverse braiding. -/
theorem adjoint_passQ₂ (Y : K.Component χ) :
    (component₂Dagger χ).adjoint (passQ₂ p Y) =
      braidInvQ₂ X Y ≫ ((toExtComponent χ).map p ▷ (toExtComponent χ).obj Y) := by
  have hadj₂ : (component₂Dagger χ).adjoint ((toExtComponent χ).map p) = (toExtComponent χ).map p := by
    rw [← toExtComponent_adjoint, hadj]
  rw [passQ₂_def, (component₂Dagger χ).adjoint_comp, braidQ₂_adjoint,
    (component₂Dagger χ).adjoint_whiskerRight, hadj₂]

include hidem hadj in
/-- The passage past an idempotent followed by its adjoint is the idempotent whiskered by the
    object. -/
@[reassoc]
theorem passQ₂_comp_adjoint (Y : K.Component χ) :
    passQ₂ p Y ≫ (component₂Dagger χ).adjoint (passQ₂ p Y) =
      (toExtComponent χ).map p ▷ (toExtComponent χ).obj Y := by
  rw [adjoint_passQ₂ p hadj, passQ₂_def, Category.assoc, braidQ₂_hom_inv_assoc, ← comp_whiskerRight,
    toExt_idem p hidem]

include hidem hadj in
/-- The adjoint of the passage past an idempotent followed by the passage is the object whiskered
    by the idempotent. -/
@[reassoc]
theorem adjoint_comp_passQ₂ (Y : K.Component χ) :
    (component₂Dagger χ).adjoint (passQ₂ p Y) ≫ passQ₂ p Y =
      (toExtComponent χ).obj Y ◁ (toExtComponent χ).map p := by
  rw [adjoint_passQ₂ p hadj, passQ₂_def, Category.assoc, ← comp_whiskerRight_assoc, toExt_idem p hidem,
    passQ₂_commute, braidQ₂_inv_hom_assoc]

include hZ hp hidem hadj in
/-- **The passage is natural**: every map with the extras is passed. -/
theorem cQ₂_natural {Y Y' : χ.ext.Ambient} (f : objQ₂ Y ⟶ objQ₂ Y') :
    PassesHom _ (cQ₂ p Y) (cQ₂ p Y') f := by
  let F : (toExtComponent χ).obj (wQ K χ Y.obj.X.word) ⟶
      (toExtComponent χ).obj (wQ K χ Y'.obj.X.word) := fromWordQ₂ Y ≫ f ≫ toWordQ₂ Y'
  have hF := passedQ₂_all G p hZ hp hidem hadj F
  unfold PassedQ₂ PassesHom at hF
  have e1 : f ≫ toWordQ₂ Y' = toWordQ₂ Y ≫ F := (toWordQ₂_fromWordQ₂_assoc Y _).symm
  have e2 : F ≫ fromWordQ₂ Y' = fromWordQ₂ Y ≫ f := by
    change (fromWordQ₂ Y ≫ f ≫ toWordQ₂ Y') ≫ fromWordQ₂ Y' = _
    rw [Category.assoc, Category.assoc, toWordQ₂_fromWordQ₂, Category.comp_id]
  unfold PassesHom cQ₂
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, e1, MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% hF, ← comp_whiskerRight, e2, comp_whiskerRight]
  simp only [Category.assoc]

/-- **The passage is determined by its value on the word**: a passage arrow `d` past `Y` for
which the retraction onto the word is passed, with the compressed braiding on the word, is the
passage `cQ₂`. -/
theorem cQ₂_unique {Y : χ.ext.Ambient} {d : (toExtComponent χ).obj X ⊗ objQ₂ Y ⟶ objQ₂ Y ⊗ (toExtComponent χ).obj X}
    {dW : (toExtComponent χ).obj X ⊗ (toExtComponent χ).obj (wQ K χ Y.obj.X.word) ⟶
      (toExtComponent χ).obj (wQ K χ Y.obj.X.word) ⊗ (toExtComponent χ).obj X}
    (h : PassesHom _ d dW (toWordQ₂ Y)) (hW : dW = passQ₂ p (wQ K χ Y.obj.X.word)) :
    d = cQ₂ p Y := by
  unfold PassesHom at h
  unfold cQ₂
  rw [← hW, reassoc_of% h, ← comp_whiskerRight, toWordQ₂_fromWordQ₂, id_whiskerRight, Category.comp_id]

include hZ hp hidem hadj in
/-- **The passage is monoidal**: past a tensor product it is the hexagon of the passages. -/
theorem cQ₂_tensor (Y Y' : χ.ext.Ambient) :
    cQ₂ p (Y ⊗ Y') = tensorPassageHom _ (cQ₂ p Y) (cQ₂ p Y') := by
  have ht := passesHom_tensor
    (cQ₂_natural G p hZ hp hidem hadj (Y' := extWord Φ χ.ext.E χ.ext.t Y.obj.X.word) (toWordQ₂ Y))
    (cQ₂_natural G p hZ hp hidem hadj (Y' := extWord Φ χ.ext.E χ.ext.t Y'.obj.X.word) (toWordQ₂ Y'))
  have ht2 := (ht.congr rfl (congrArg₂ (tensorPassageHom _) (cQ₂_word p _) (cQ₂_word p _))).of_eq
    (toWordQ₂_tensor Y Y').symm
  exact (cQ₂_unique p ht2 (passQ₂_tensor p hidem _ _)).symm

/-- The adjoint of the crossing past an idempotent is the reverse crossing through the word
    readings. -/
theorem adjoint_cQ₂ (Y : χ.ext.Ambient) :
    (component₂Dagger χ).adjoint (cQ₂ p Y) =
      (toWordQ₂ Y ▷ (toExtComponent χ).obj X) ≫
        (component₂Dagger χ).adjoint (passQ₂ p (wQ K χ Y.obj.X.word)) ≫
          ((toExtComponent χ).obj X ◁ fromWordQ₂ Y) := by
  unfold cQ₂
  rw [(component₂Dagger χ).adjoint_comp, (component₂Dagger χ).adjoint_comp,
    (component₂Dagger χ).adjoint_whiskerLeft, (component₂Dagger χ).adjoint_whiskerRight,
    adjoint_toWordQ₂, adjoint_fromWordQ₂, Category.assoc]

include hZ hp hidem hadj in
/-- The passage is a partial isometry from the compression by `p` on the left. -/
theorem cQ₂_comp_adjoint (Y : χ.ext.Ambient) :
    cQ₂ p Y ≫ (component₂Dagger χ).adjoint (cQ₂ p Y) =
      (toExtComponent χ).map p ▷ objQ₂ Y := by
  have hE := passedQ₂_all G p hZ hp hidem hadj (fromWordQ₂ Y ≫ toWordQ₂ Y)
  unfold PassedQ₂ PassesHom at hE
  rw [adjoint_cQ₂]
  unfold cQ₂
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, ← reassoc_of% hE, passQ₂_comp_adjoint_assoc p hidem hadj,
    ← MonoidalCategory.whiskerLeft_comp_assoc, toWordQ₂_fromWordQ₂_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp, toWordQ₂_fromWordQ₂, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

include hZ hp hidem hadj in
/-- The passage is a partial isometry onto the compression by `p` on the right. -/
theorem adjoint_comp_cQ₂ (Y : χ.ext.Ambient) :
    (component₂Dagger χ).adjoint (cQ₂ p Y) ≫ cQ₂ p Y =
      objQ₂ Y ◁ (toExtComponent χ).map p := by
  have hE := passedQ₂_all G p hZ hp hidem hadj (fromWordQ₂ Y ≫ toWordQ₂ Y)
  unfold PassedQ₂ PassesHom at hE
  rw [adjoint_cQ₂]
  unfold cQ₂
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hE, adjoint_comp_passQ₂_assoc p hidem hadj,
    ← comp_whiskerRight, whisker_exchange, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, toWordQ₂_fromWordQ₂_assoc, toWordQ₂_fromWordQ₂, id_whiskerRight,
    Category.id_comp]

include hidem in
/-- The half-braiding absorbs the projection on the left. -/
@[reassoc]
theorem cQ₂_absorb_left (Y : χ.ext.Ambient) :
    ((toExtComponent χ).map p ▷ objQ₂ Y) ≫ cQ₂ p Y = cQ₂ p Y := by
  unfold cQ₂
  rw [← whisker_exchange_assoc, passQ₂_absorb_left_assoc p hidem]

include hidem in
/-- The half-braiding absorbs the projection on the right. -/
@[reassoc]
theorem cQ₂_absorb_right (Y : χ.ext.Ambient) :
    cQ₂ p Y ≫ (objQ₂ Y ◁ (toExtComponent χ).map p) = cQ₂ p Y := by
  unfold cQ₂
  simp only [Category.assoc]
  rw [← whisker_exchange, passQ₂_absorb_right_assoc p hidem]

end Passage

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
