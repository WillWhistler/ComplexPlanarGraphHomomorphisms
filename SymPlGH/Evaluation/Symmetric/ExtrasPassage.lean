module

public import SymPlGH.Evaluation.Symmetric.ZeroGradeCabling
public import SymPlGH.Evaluation.Symmetric.ExtensionCenter
public import SymPlGH.Evaluation.Symmetric.ProjectedPassage
public import SymPlGH.Evaluation.Symmetric.PaletteInclusion
public import SymPlGH.Evaluation.Symmetric.ComponentInputs

/-!
# The even objects of a unit component pass the maps with the extras

See Lemma 17.16 (the indicated central functor from `ℰ`) and Section
17. The grade projectors of a unit component on a strand
word, read with the extras, are its total-grade projectors (`toExtComponent_projection_word`).
An object `X` of a unit component with a self-adjoint idempotent `p` of total grade one passes a
map with the extras when it commutes with the braiding read with the extras and compressed by
`p` (`PassedQ₂`). The extras are passed: `X` is a retract of the strand word of its idempotent,
whose grade-one block passes them (`ZeroGradePasses`, `passedQ₂_extra`). Hence every matrix with
the extras between strand words is passed (`passedQ₂_genQ₂`), and so is every arrow of the
component with the extras between readings of objects of the unit component (`passedQ₂_all`): a
symbol of the extended opening is the reading of a symbol of the first opening followed by a map
of ranges with the extras.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false


namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open scoped Kronecker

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

variable (χ : K.ComponentDatum) (G : K.OpenedGrades χ)

/-- The reading of a unit component with the extras is additive. -/
theorem to_ext_component_additive : (toExtComponent χ).Additive :=
  ⟨toExtComponent_map_add χ _ _⟩

attribute [local instance] to_ext_component_additive

/-- The functor to the extended component preserves tensor products. -/
theorem toExtComponent_tensorHom {X Y X' Y' : K.Component χ} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (toExtComponent χ).map (f ⊗ₘ g) = (toExtComponent χ).map f ⊗ₘ (toExtComponent χ).map g := by
  rw [MonoidalCategory.tensorHom_def, Functor.map_comp, toExtComponent_whiskerRight,
    toExtComponent_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def _ _).symm

/-- The grade projection at a nontrivial grade vanishes on the unit object. -/
theorem projection_unit_ne {a : G.Γ} (ha : a ≠ 1) :
    (G.grades.projection a).app (𝟙_ (K.Component χ)) = 0 := by
  have h := G.grades.orthogonal (𝟙_ (K.Component χ)) ha
  rwa [G.grades.unit, Category.comp_id] at h

/-- The image in the extended component of a grade projection on the empty word is the identity at
    the trivial grade and zero otherwise. -/
theorem toExtComponent_projection_empty (a : G.Γ) :
    (toExtComponent χ).map ((G.grades.projection a).app (wQ K χ .empty)) =
      totalGrade (eQ₂ χ) (gradeP₂ χ G) .empty a := by
  rw [totalGrade_empty]
  by_cases ha : a = 1
  · subst ha
    simp only [ite_true]
    exact (congrArg (toExtComponent χ).map G.grades.unit).trans ((toExtComponent χ).map_id _)
  · simp only [ha, ite_false]
    have h0 : (G.grades.projection a).app (wQ K χ .empty) = 0 := projection_unit_ne χ G ha
    rw [h0]
    exact (toExtComponent χ).map_zero _ _

/-- The image in the extended component of a tensor product of word endomorphisms is the tensor
    product of the images. -/
theorem toExtComponent_tensor_words {A B : Word Unit} {f : wQ K χ A ⟶ wQ K χ A}
    {g : wQ K χ B ⟶ wQ K χ B} {f' : wQ₂ χ A ⟶ wQ₂ χ A} {g' : wQ₂ χ B ⟶ wQ₂ χ B}
    (hf : (toExtComponent χ).map f = f') (hg : (toExtComponent χ).map g = g') :
    (toExtComponent χ).map (X := wQ K χ A ⊗ wQ K χ B) (Y := wQ K χ A ⊗ wQ K χ B) (f ⊗ₘ g) =
      (eQ₂ χ A B).hom ≫ (f' ⊗ₘ g') ≫ (eQ₂ χ A B).inv := by
  subst hf hg
  simp only [eQ₂, Iso.refl_hom, Iso.refl_inv]
  exact (toExtComponent_tensorHom χ f g).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Grade projections of tensor words are carried to the extended component when they are for each
    factor. -/
theorem toExtComponent_projection_tensor (A B : Word Unit)
    (hA : ∀ b, (toExtComponent χ).map ((G.grades.projection b).app (wQ K χ A)) =
      totalGrade (eQ₂ χ) (gradeP₂ χ G) A b)
    (hB : ∀ b, (toExtComponent χ).map ((G.grades.projection b).app (wQ K χ B)) =
      totalGrade (eQ₂ χ) (gradeP₂ χ G) B b) (a : G.Γ) :
    (toExtComponent χ).map ((G.grades.projection a).app (wQ K χ (.tensor A B))) =
      totalGrade (eQ₂ χ) (gradeP₂ χ G) (.tensor A B) a := by
  rw [totalGrade_tensor]
  change (toExtComponent χ).map (X := wQ K χ A ⊗ wQ K χ B) (Y := wQ K χ A ⊗ wQ K χ B)
    ((G.grades.projection a).app (wQ K χ A ⊗ wQ K χ B)) = _
  rw [projection_tensor_sum G.grades (wQ K χ A) (wQ K χ B) a, Functor.map_sum]
  have hs : (eQ₂ χ A B).hom ≫ (∑ b, totalGrade (eQ₂ χ) (gradeP₂ χ G) A b ⊗ₘ
      totalGrade (eQ₂ χ) (gradeP₂ χ G) B (b⁻¹ * a)) ≫ (eQ₂ χ A B).inv =
      ∑ b, (eQ₂ χ A B).hom ≫ (totalGrade (eQ₂ χ) (gradeP₂ χ G) A b ⊗ₘ
        totalGrade (eQ₂ χ) (gradeP₂ χ G) B (b⁻¹ * a)) ≫ (eQ₂ χ A B).inv := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact (Finset.sum_congr rfl fun b _ => toExtComponent_tensor_words χ (hA b) (hB _)).trans hs.symm

/-- **The grades of a strand word, read with the extras, are its total grades.** -/
theorem toExtComponent_projection_word (W : Word Unit) (a : G.Γ) :
    (toExtComponent χ).map ((G.grades.projection a).app (wQ K χ W)) =
      totalGrade (eQ₂ χ) (gradeP₂ χ G) W a := by
  induction W generalizing a with
  | empty => exact toExtComponent_projection_empty χ G a
  | letter u => cases u; rfl
  | tensor A B hA hB => exact toExtComponent_projection_tensor χ G A B hA hB a


/-! ### The braiding of a unit component read with the extras -/

variable {χ}

/-- The braiding of a unit component read with the extras. -/
def braidQ₂ (X Y : K.Component χ) :
    (toExtComponent χ).obj X ⊗ (toExtComponent χ).obj Y ⟶
      (toExtComponent χ).obj Y ⊗ (toExtComponent χ).obj X :=
  (toExtComponent χ).map (β_ X Y).hom

/-- The inverse braiding of a unit component read with the extras. -/
def braidInvQ₂ (X Y : K.Component χ) :
    (toExtComponent χ).obj Y ⊗ (toExtComponent χ).obj X ⟶
      (toExtComponent χ).obj X ⊗ (toExtComponent χ).obj Y :=
  (toExtComponent χ).map (β_ X Y).inv

/-- The braiding in the extended component is natural in its right argument. -/
theorem braidQ₂_natural_right (X : K.Component χ) {Y Y' : K.Component χ} (h : Y ⟶ Y') :
    ((toExtComponent χ).obj X ◁ (toExtComponent χ).map h) ≫ braidQ₂ X Y' =
      braidQ₂ X Y ≫ ((toExtComponent χ).map h ▷ (toExtComponent χ).obj X) := by
  have h1 := congrArg (toExtComponent χ).map (BraidedCategory.braiding_naturality_right X h)
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_whiskerLeft,
    toExtComponent_whiskerRight] at h1
  exact h1

/-- The braiding in the extended component is natural on the left. -/
theorem braidQ₂_natural_left {X X' : K.Component χ} (h : X ⟶ X') (Y : K.Component χ) :
    ((toExtComponent χ).map h ▷ (toExtComponent χ).obj Y) ≫ braidQ₂ X' Y =
      braidQ₂ X Y ≫ ((toExtComponent χ).obj Y ◁ (toExtComponent χ).map h) := by
  have h1 := congrArg (toExtComponent χ).map (BraidedCategory.braiding_naturality_left h Y)
  rw [Functor.map_comp, Functor.map_comp, toExtComponent_whiskerLeft,
    toExtComponent_whiskerRight] at h1
  exact h1

/-- The braiding past a tensor product is the tensor passage. -/
theorem braidQ₂_tensor_right (X Y Y' : K.Component χ) :
    braidQ₂ X (Y ⊗ Y') = tensorPassageHom _ (braidQ₂ X Y) (braidQ₂ X Y') :=
  toExtComponent_braiding_tensor_right χ X Y Y'

/-- The braiding of a tensor product is the left tensor passage. -/
theorem braidQ₂_tensor_left (X X' Y : K.Component χ) :
    braidQ₂ (X ⊗ X') Y = leftTensorPassageHom (braidQ₂ X Y) (braidQ₂ X' Y) :=
  toExtComponent_braiding_tensor_left χ X X' Y

/-- The adjoint of the braiding is the inverse braiding. -/
theorem braidQ₂_adjoint (X Y : K.Component χ) :
    (component₂Dagger χ).adjoint (braidQ₂ X Y) = braidInvQ₂ X Y := by
  have h1 := toExtComponent_adjoint χ (β_ X Y).hom
  have h2 : (K.componentDagger χ).adjoint (β_ X Y).hom = (β_ X Y).inv :=
    component_braiding_unitary χ X.as Y.as
  rw [h2] at h1
  exact h1.symm

/-- The braiding in the extended component followed by its inverse is the identity. -/
@[reassoc]
theorem braidQ₂_hom_inv (X Y : K.Component χ) : braidQ₂ X Y ≫ braidInvQ₂ X Y = 𝟙 _ :=
  ((toExtComponent χ).map_comp _ _).symm.trans
    ((congrArg (toExtComponent χ).map (Iso.hom_inv_id _)).trans ((toExtComponent χ).map_id _))

/-- The inverse braiding in the extended component followed by the braiding is the identity. -/
@[reassoc]
theorem braidQ₂_inv_hom (X Y : K.Component χ) : braidInvQ₂ X Y ≫ braidQ₂ X Y = 𝟙 _ :=
  ((toExtComponent χ).map_comp _ _).symm.trans
    ((congrArg (toExtComponent χ).map (Iso.inv_hom_id _)).trans ((toExtComponent χ).map_id _))

/-! ### Passage of a projected object of a unit component -/

section Passer

variable {X : K.Component χ} (p : X ⟶ X)

/-- The passage of `X`, compressed by `p`, past `Y`, read with the extras. -/
def passQ₂ (Y : K.Component χ) :
    (toExtComponent χ).obj X ⊗ (toExtComponent χ).obj Y ⟶
      (toExtComponent χ).obj Y ⊗ (toExtComponent χ).obj X :=
  projPassage ((toExtComponent χ).map p) (braidQ₂ X Y)

/-- The passage of a projection `p` past `Y` is the image of `p` whiskered by `Y`, followed by the
    braiding. -/
theorem passQ₂_def (Y : K.Component χ) :
    passQ₂ p Y = ((toExtComponent χ).map p ▷ (toExtComponent χ).obj Y) ≫ braidQ₂ X Y := rfl

/-- **A map with the extras passed by `X` compressed by `p`.** -/
def PassedQ₂ {Y Y' : K.Component χ} (f : (toExtComponent χ).obj Y ⟶ (toExtComponent χ).obj Y') :
    Prop :=
  PassesHom _ (passQ₂ p Y) (passQ₂ p Y') f

/-- The reading of a map of the unit component is passed, by naturality of the braiding. -/
theorem passedQ₂_map {Y Y' : K.Component χ} (h : Y ⟶ Y') : PassedQ₂ p ((toExtComponent χ).map h) := by
  unfold PassedQ₂ PassesHom
  rw [passQ₂_def, passQ₂_def, whisker_exchange_assoc, braidQ₂_natural_right, Category.assoc]

/-- The projection commutes with the braiding. -/
theorem passQ₂_commute (Y : K.Component χ) :
    ((toExtComponent χ).map p ▷ (toExtComponent χ).obj Y) ≫ braidQ₂ X Y =
      braidQ₂ X Y ≫ ((toExtComponent χ).obj Y ◁ (toExtComponent χ).map p) :=
  braidQ₂_natural_left p Y

variable (hidem : p ≫ p = p)

include hidem in
/-- The image of an idempotent is idempotent. -/
theorem toExt_idem : (toExtComponent χ).map p ≫ (toExtComponent χ).map p = (toExtComponent χ).map p := by
  rw [← Functor.map_comp, hidem]

include hidem in
/-- The tensor product of two arrows passed by the extras is passed by the extras. -/
theorem passedQ₂_tensor {Y Y' Z Z' : K.Component χ}
    {f : (toExtComponent χ).obj Y ⟶ (toExtComponent χ).obj Y'}
    {g : (toExtComponent χ).obj Z ⟶ (toExtComponent χ).obj Z'}
    (hf : PassedQ₂ p f) (hg : PassedQ₂ p g) :
    PassedQ₂ p (Y := Y ⊗ Z) (Y' := Y' ⊗ Z') (f ⊗ₘ g) := by
  have h := passesHom_tensor hf hg
  have e1 : tensorPassageHom _ (passQ₂ p Y) (passQ₂ p Z) = passQ₂ p (Y ⊗ Z) :=
    (tensorPassageHom_proj _ (toExt_idem p hidem) (passQ₂_commute p Y)).trans
      (congrArg _ (braidQ₂_tensor_right X Y Z).symm)
  have e2 : tensorPassageHom _ (passQ₂ p Y') (passQ₂ p Z') = passQ₂ p (Y' ⊗ Z') :=
    (tensorPassageHom_proj _ (toExt_idem p hidem) (passQ₂_commute p Y')).trans
      (congrArg _ (braidQ₂_tensor_right X Y' Z').symm)
  rw [e1, e2] at h
  exact h

variable (hadj : (K.componentDagger χ).adjoint p = p)

include hidem hadj in
/-- The adjoint of an arrow passed by the extras is passed by the extras. -/
theorem passedQ₂_adjoint {Y Y' : K.Component χ}
    {f : (toExtComponent χ).obj Y ⟶ (toExtComponent χ).obj Y'} (hf : PassedQ₂ p f) :
    PassedQ₂ p ((component₂Dagger χ).adjoint f) := by
  have he := toExt_idem p hidem
  have hadj₂ : (component₂Dagger χ).adjoint ((toExtComponent χ).map p) = (toExtComponent χ).map p := by
    rw [← toExtComponent_adjoint, hadj]
  have adjP : ∀ W : K.Component χ,
      (component₂Dagger χ).adjoint (projPassage ((toExtComponent χ).map p) (braidQ₂ X W)) =
      braidInvQ₂ X W ≫ ((toExtComponent χ).map p ▷ (toExtComponent χ).obj W) := by
    intro W
    rw [projPassage, (component₂Dagger χ).adjoint_comp, braidQ₂_adjoint,
      (component₂Dagger χ).adjoint_whiskerRight, hadj₂]
  refine passesHom_adjoint (component₂Dagger χ) ((toExtComponent χ).map p)
    (projPassage_absorb_left _ he _) ?_ ?_ (projPassage_absorb_right _ he (passQ₂_commute p Y')) hf
  · rw [adjP, projPassage, Category.assoc, ← comp_whiskerRight_assoc, he, passQ₂_commute,
      braidQ₂_inv_hom_assoc]
  · rw [adjP, projPassage, Category.assoc, braidQ₂_hom_inv_assoc, ← comp_whiskerRight, he]

/-! #### The passing object retracts onto the word of its idempotent -/

/-- The range of `F₁` underlying an object of a unit component. -/
abbrev rangeOf (Y : K.Component χ) : Φ.Ranges := Y.as

variable (X) in
/-- The retraction of an object of a unit component onto the strand word of its idempotent. -/
abbrev toWordQ : X ⟶ wQ K χ (rangeOf X).obj.X.word :=
  K.inComponent χ (toStrict Φ (rangeOf X))

variable (X) in
/-- The section of the retraction onto the strand word. -/
abbrev fromWordQ : wQ K χ (rangeOf X).obj.X.word ⟶ X :=
  K.inComponent χ (fromStrict Φ (rangeOf X))

/-- The component inclusion carries composites to composites. -/
theorem inComponent_comp' {R R' R'' : Φ.Ranges} (f : R ⟶ R') (g : R' ⟶ R'') :
    K.inComponent χ f ≫ K.inComponent χ g = K.inComponent χ (f ≫ g) :=
  ((toComponent χ).map_comp _ _).symm.trans
    (congrArg (toComponent χ).map ((CompactOpening.inclusion (centralImage K.J) K.fib).map_comp f g).symm)

/-- The component inclusion carries identities to identities. -/
theorem inComponent_id' (R : Φ.Ranges) : K.inComponent χ (𝟙 R) = 𝟙 _ :=
  (congrArg (toComponent χ).map ((CompactOpening.inclusion (centralImage K.J) K.fib).map_id _)).trans
    ((toComponent χ).map_id _)

variable (X) in
/-- The map to the word followed by the map back is the identity. -/
theorem toWordQ_fromWordQ : toWordQ X ≫ fromWordQ X = 𝟙 X :=
  (inComponent_comp' _ _).trans ((congrArg (K.inComponent χ) (toStrict_fromStrict Φ (rangeOf X))).trans
    (inComponent_id' _))

variable (X) in
/-- **The grade-one projector of an object is the one of its strand word, cut down.** -/
theorem projection_one_retract :
    (G.grades.projection 1).app X =
      toWordQ X ≫ (G.grades.projection 1).app (wQ K χ (rangeOf X).obj.X.word) ≫ fromWordQ X := by
  have n := (G.grades.projection 1).naturality (toWordQ X)
  calc (G.grades.projection 1).app X = (G.grades.projection 1).app X ≫ toWordQ X ≫ fromWordQ X :=
        ((congrArg ((G.grades.projection 1).app X ≫ ·) (toWordQ_fromWordQ X)).trans
          (Category.comp_id _)).symm
    _ = ((G.grades.projection 1).app X ≫ toWordQ X) ≫ fromWordQ X := (Category.assoc _ _ _).symm
    _ = (toWordQ X ≫ (G.grades.projection 1).app (wQ K χ (rangeOf X).obj.X.word)) ≫ fromWordQ X :=
        congrArg (· ≫ fromWordQ X) n.symm
    _ = _ := Category.assoc _ _ _

/-! #### The extras -/

/-- The zero-grade passage with its identity comparisons removed. -/
theorem cross_of_zeroGrade (V : Word Unit) {A B : Word Unit} (f : wQ₂ χ A ⟶ wQ₂ χ B)
    (h : (eQ₂ χ V A).hom ≫ (totalGrade (eQ₂ χ) (gradeP₂ χ G) V 1 ⊗ₘ f) ≫
        (eQ₂ χ V B).inv ≫ genQ₂ χ (Φ.passage.c V B) (homSpan_le_extend _ _ (Φ.passage.mem V B)) =
      (eQ₂ χ V A).hom ≫ (totalGrade (eQ₂ χ) (gradeP₂ χ G) V 1 ▷ wQ₂ χ A) ≫ (eQ₂ χ V A).inv ≫
        genQ₂ χ (Φ.passage.c V A) (homSpan_le_extend _ _ (Φ.passage.mem V A)) ≫ (eQ₂ χ A V).hom ≫
        (f ▷ wQ₂ χ V) ≫ (eQ₂ χ B V).inv) :
    (totalGrade (eQ₂ χ) (gradeP₂ χ G) V 1 ⊗ₘ f) ≫ crossQ₂ χ V B =
      (totalGrade (eQ₂ χ) (gradeP₂ χ G) V 1 ▷ wQ₂ χ A) ≫ crossQ₂ χ V A ≫ (f ▷ wQ₂ χ V) := by
  simp only [crossQ₂, eQ₂, Iso.refl_hom, Iso.refl_inv] at h ⊢
  repeat erw [Category.id_comp] at h
  repeat erw [Category.comp_id] at h
  repeat erw [Category.id_comp]
  repeat erw [Category.comp_id]
  exact h

/-- A map between strand words satisfying the zero-grade passage is passed by the word `V`
compressed by its grade-one projector. -/
theorem passedQ₂_of_cross (V : Word Unit) {A B : Word Unit} (f : wQ₂ χ A ⟶ wQ₂ χ B)
    (hf : (totalGrade (eQ₂ χ) (gradeP₂ χ G) V 1 ⊗ₘ f) ≫ crossQ₂ χ V B =
      (totalGrade (eQ₂ χ) (gradeP₂ χ G) V 1 ▷ wQ₂ χ A) ≫ crossQ₂ χ V A ≫ (f ▷ wQ₂ χ V)) :
    PassedQ₂ (X := wQ K χ V) ((G.grades.projection 1).app (wQ K χ V))
      (Y := wQ K χ A) (Y' := wQ K χ B) f := by
  have e2 : ∀ W : Word Unit, braidQ₂ (wQ K χ V) (wQ K χ W) = crossQ₂ χ V W :=
    fun W => (crossQ₂_eq χ V W).symm
  exact passesHom_proj_congr _ (toExtComponent_projection_word χ G V 1) (e2 A) (e2 B) hf

include G in
/-- **The extras pass a word of total grade one** (Lemma 16.4), as a passage of the strand word
compressed by its grade-one projector. -/
theorem passedQ₂_extra_word (hZ : ZeroGradePasses χ G) (V : Word Unit) {A B : Word Unit}
    (g : χ.ext.E A B) :
    PassedQ₂ (X := wQ K χ V) ((G.grades.projection 1).app (wQ K χ V))
      (Y := wQ K χ A) (Y' := wQ K χ B) (genQ₂ χ (χ.ext.t g) (extra_mem g)) :=
  passedQ₂_of_cross G V _ (cross_of_zeroGrade G V _ (hZ V g))

include G in
/-- **The extras pass every object compressed by an idempotent of total grade one.** -/
theorem passedQ₂_extra (hZ : ZeroGradePasses χ G) (hp : p ≫ (G.grades.projection 1).app X = p)
    {A B : Word Unit} (g : χ.ext.E A B) :
    PassedQ₂ p (Y := wQ K χ A) (Y' := wQ K χ B) (genQ₂ χ (χ.ext.t g) (extra_mem g)) := by
  have hs : (toExtComponent χ).map p = (toExtComponent χ).map p ≫ (toExtComponent χ).map (toWordQ X) ≫
      (toExtComponent χ).map ((G.grades.projection 1).app
        (wQ K χ (rangeOf X).obj.X.word)) ≫ (toExtComponent χ).map (fromWordQ X) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← projection_one_retract G X, hp]
  exact passesHom_proj_retract _ hs (braidQ₂_natural_left (fromWordQ X) _)
    (braidQ₂_natural_left (fromWordQ X) _) (passedQ₂_extra_word (G := G) hZ _ g)

/-! #### The generated maps with the extras -/

/-- The generator arrow of a zero matrix is zero. -/
theorem genQ₂_zero {A B : Word Unit}
    (h0 : (0 : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B) ∈
      (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B) :
    genQ₂ χ (0 : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B) h0 = 0 := by
  unfold genQ₂ inComponent₂
  rw [extMap_zero]
  erw [Functor.map_zero, Functor.map_zero]

/-- A generated map of `F₁` read with the extras is passed. -/
theorem passedQ₂_lift {A B : Word Unit} {m : Word.Mat F₁.dim A B} (hm : m ∈ F₁.homSpan A B) :
    PassedQ₂ p (Y := wQ K χ A) (Y' := wQ K χ B) (genQ₂ χ m (homSpan_le_extend A B hm)) := by
  have h := passedQ₂_map p (genQ K χ (Obj.ofMem (X := ⟨A⟩) (Y := ⟨B⟩) m hm))
  rw [← toExtComponent_genQ] at h
  exact h

/-- The matrices with the extras whose maps are passed. -/
def passedSpanQ₂ (A B : Word Unit) :
    Submodule ℂ (Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B) where
  carrier := {m | ∃ hm : m ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B,
    PassedQ₂ p (Y := wQ K χ A) (Y' := wQ K χ B) (genQ₂ χ m hm)}
  add_mem' := by
    rintro g h ⟨hg, pg⟩ ⟨hh, ph⟩
    refine ⟨Submodule.add_mem _ hg hh, ?_⟩
    rw [genQ₂_add hg hh]
    exact passesHom_add pg ph
  zero_mem' := ⟨Submodule.zero_mem _, by rw [genQ₂_zero]; exact passesHom_zero⟩
  smul_mem' := by
    rintro c g ⟨hg, pg⟩
    refine ⟨Submodule.smul_mem _ c hg, ?_⟩
    rw [genQ₂_smul c hg]
    exact passesHom_smul c pg

include G in
/-- **Every generated map with the extras is passed** by an object compressed by a self-adjoint
idempotent of total grade one: the passed matrices contain the generators of `F₁` (naturality of
the braiding) and the extras (`ZeroGradePasses`), and are closed under composition, tensor products
and adjoints. -/
theorem passedQ₂_genQ₂ (hZ : ZeroGradePasses χ G) (hp : p ≫ (G.grades.projection 1).app X = p)
    (hidem : p ≫ p = p) (hadj : (K.componentDagger χ).adjoint p = p)
    {A B : Word Unit} {m : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    (hm : m ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B) :
    PassedQ₂ p (Y := wQ K χ A) (Y' := wQ K χ B) (genQ₂ χ m hm) := by
  have hle := (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan_le (passedSpanQ₂ p)
    (fun {X' Y'} g => by
      rcases g with g | e
      · exact ⟨_, passedQ₂_lift p (F₁.gen_mem g)⟩
      · exact ⟨_, passedQ₂_extra (G := G) p hZ hp e⟩)
    (fun X' => ⟨_, passedQ₂_lift p (F₁.one_mem X')⟩)
    (fun X' Y' Z => ⟨_, passedQ₂_lift p (F₁.read_mem (.assoc X' Y' Z))⟩)
    (fun X' => ⟨_, passedQ₂_lift p (F₁.read_mem (.unitL X'))⟩)
    (fun X' => ⟨_, passedQ₂_lift p (F₁.read_mem (.unitR X'))⟩)
    (fun {X' Y' Z} {g h} ⟨hg, pg⟩ ⟨hh, ph⟩ => by
      refine ⟨(extendAlphabet F₁ χ.ext.E χ.ext.t).comp_mem hg hh, ?_⟩
      rw [genQ₂_comp hg hh]
      exact passesHom_comp pg ph)
    (fun {X' Y' Z W} {g h} ⟨hg, pg⟩ ⟨hh, ph⟩ => by
      refine ⟨(extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem hg hh, ?_⟩
      have e : genQ₂ χ (A := .tensor X' Z) (B := .tensor Y' W) (g ⊗ₖ h)
          ((extendAlphabet F₁ χ.ext.E χ.ext.t).tensor_mem hg hh) = genQ₂ χ g hg ⊗ₘ genQ₂ χ h hh := by
        rw [genQ₂_tensor hg hh]
        simp only [eQ₂, Iso.refl_hom, Iso.refl_inv]
        repeat erw [Category.id_comp]
        repeat erw [Category.comp_id]
      have t := passedQ₂_tensor p hidem pg ph
      rw [e]
      exact t)
    (fun {X' Y'} {g} ⟨hg, pg⟩ => by
      refine ⟨(extendAlphabet F₁ χ.ext.E χ.ext.t).adjoint_mem hg, ?_⟩
      have t := passedQ₂_adjoint p hidem hadj pg
      rw [genQ₂_adjoint hg]
      exact t)
    A B
  obtain ⟨_, h⟩ := hle hm
  exact h

omit p in
/-- The extended component image of an opened arrow is its image under the second component
    functor. -/
theorem toExtComponent_map_toComponent {R R' : K.Opened₁} (g : R ⟶ R') :
    (toExtComponent χ).map ((toComponent χ).map g) = (toComponent₂ χ).map (χ.ext.mapO.map g) := rfl

/-! #### Every map with the extras between readings of a unit component -/

include G in
/-- **A map of ranges with the extras between readings of ranges of `F₁` is passed**: it is the
map of a matrix with the extras between their words, cut down by the retractions. -/
theorem passedQ₂_inComponent₂ (hZ : ZeroGradePasses χ G) (hp : p ≫ (G.grades.projection 1).app X = p)
    (hidem : p ≫ p = p) (hadj : (K.componentDagger χ).adjoint p = p) {R R' : Φ.Ranges}
    (s : (rangeInclusion χ.ext.E χ.ext.t Φ).obj R ⟶ (rangeInclusion χ.ext.E χ.ext.t Φ).obj R') :
    PassedQ₂ p (Y := (toComponent χ).obj R) (Y' := (toComponent χ).obj R') (inComponent₂ χ s) := by
  let m := (rangeInclusion χ.ext.E χ.ext.t Φ).map (fromStrict Φ R) ≫ s ≫
    (rangeInclusion χ.ext.E χ.ext.t Φ).map (toStrict Φ R')
  have hm : PassedQ₂ p (Y := wQ K χ R.obj.X.word) (Y' := wQ K χ R'.obj.X.word) (inComponent₂ χ m) := by
    have h := passedQ₂_genQ₂ G p hZ hp hidem hadj m.hom.f.2
    refine h.of_eq ?_
    unfold genQ₂
    exact congrArg (inComponent₂ χ) (eq_extMap m).symm
  have amb : (rangeInclusion χ.ext.E χ.ext.t Φ).map (toStrict Φ R) ≫ m ≫
      (rangeInclusion χ.ext.E χ.ext.t Φ).map (fromStrict Φ R') = s := by
    have e1 : ∀ {Z : ExtRanges (extendAlphabet F₁ χ.ext.E χ.ext.t)}
        (h : (rangeInclusion χ.ext.E χ.ext.t Φ).obj R ⟶ Z),
        (rangeInclusion χ.ext.E χ.ext.t Φ).map (toStrict Φ R) ≫
          (rangeInclusion χ.ext.E χ.ext.t Φ).map (fromStrict Φ R) ≫ h = h := by
      intro Z h
      rw [← Functor.map_comp_assoc, toStrict_fromStrict, CategoryTheory.Functor.map_id, Category.id_comp]
    have e2 : (rangeInclusion χ.ext.E χ.ext.t Φ).map (toStrict Φ R') ≫
          (rangeInclusion χ.ext.E χ.ext.t Φ).map (fromStrict Φ R') = 𝟙 _ := by
      rw [← Functor.map_comp, toStrict_fromStrict, CategoryTheory.Functor.map_id]
    simp only [m, Category.assoc, e1, e2, Category.comp_id]
  have k3 : inComponent₂ χ s = inComponent₂ χ ((rangeInclusion χ.ext.E χ.ext.t Φ).map (toStrict Φ R)) ≫
      inComponent₂ χ m ≫ inComponent₂ χ ((rangeInclusion χ.ext.E χ.ext.t Φ).map (fromStrict Φ R')) := by
    rw [← inComponent₂_comp, ← inComponent₂_comp, amb]
  have k1 := toExtComponent_inComponent (χ := χ) (toStrict Φ R)
  have k2 := toExtComponent_inComponent (χ := χ) (fromStrict Φ R')
  refine (passesHom_comp (passedQ₂_map p (K.inComponent χ (toStrict Φ R)))
    (passesHom_comp hm (passedQ₂_map p (K.inComponent χ (fromStrict Φ R'))))).of_eq ?_
  rw [k1, k2]
  exact k3.symm

set_option maxHeartbeats 2000000 in
include G in
/-- **Every map with the extras between readings of objects of a unit component is passed** by
an object compressed by a self-adjoint idempotent of total grade one. A symbol `of A s x` of the
extended opening is the reading of the symbol `of A 1 x` of the first opening followed by a map
of ranges with the extras. -/
theorem passedQ₂_all (hZ : ZeroGradePasses χ G) (hp : p ≫ (G.grades.projection 1).app X = p)
    (hidem : p ≫ p = p) (hadj : (K.componentDagger χ).adjoint p = p) {Y Y' : K.Component χ}
    (f : (toExtComponent χ).obj Y ⟶ (toExtComponent χ).obj Y') : PassedQ₂ p f := by
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor
    (nullRel ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂)))).map_surjective
    (X := χ.ext.mapO.obj (rangeOf Y)) (Y := χ.ext.mapO.obj (rangeOf Y')) f
  refine hom_induction (P := fun g => PassedQ₂ p (Y := Y) (Y' := Y') ((toComponent₂ χ).map g)) g
    ?_ ?_ ?_
  · exact (passesHom_zero).of_eq (Functor.map_zero _ _ _).symm
  · intro a b ha hb
    exact (passesHom_add ha hb).of_eq (Functor.map_add _).symm
  · intro A s x
    let T := mapCoefficient (rangeInclusion χ.ext.E χ.ext.t Φ) χ.ext.τ
      (𝟙 ((centralImage K.J).obj A ⊗ rangeOf Y))
    have : IsIso T := by unfold T mapCoefficient; infer_instance
    have dec : (of A s x : CompactOpening.Hom (centralImage χ.ext.J') K.fib _ _) =
        CompactOpening.comp (mapHom (rangeInclusion χ.ext.E χ.ext.t Φ) χ.ext.τ
          (of A (𝟙 ((centralImage K.J).obj A ⊗ rangeOf Y)) x)) (source (inv T ≫ s)) := by
      rw [mapHom_of, comp_of_source]
      exact congrArg (fun u => of A u x) (IsIso.hom_inv_id_assoc T s).symm
    refine (passesHom_comp (passedQ₂_map p ((toComponent χ).map
      (of A (𝟙 ((centralImage K.J).obj A ⊗ rangeOf Y)) x)))
      (passedQ₂_inComponent₂ G p hZ hp hidem hadj (R := (centralImage K.J).obj A ⊗ rangeOf Y)
        (inv T ≫ s))).of_eq ?_
    refine Eq.trans ?_ (congrArg (toComponent₂ χ).map dec).symm
    refine Eq.trans ?_ ((toComponent₂ χ).map_comp
      (X := χ.ext.mapO.obj (rangeOf Y)) (Y := χ.ext.mapO.obj ((centralImage K.J).obj A ⊗ rangeOf Y))
      (Z := χ.ext.mapO.obj (rangeOf Y')) (χ.ext.mapO.map (of A (𝟙 _) x))
      ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map (inv T ≫ s))).symm
    exact congrArg (· ≫ inComponent₂ χ (inv T ≫ s)) (toExtComponent_map_toComponent _)

end Passer

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
