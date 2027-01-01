module

public import SymPlGH.Evaluation.Symmetric.ComponentStrict
public import SymPlGH.Evaluation.Symmetric.ZeroGradeExtras

/-!
# The crossing of strand words on the component with the extras is cabled

See Section 17 (the induction over words) and Lemma 17.16. The crossing `crossQ₂` of two strand
words on the component with the extras is the reading,
through the strict reading `toExtComponent χ`, of the braiding of the unit component on words
(`crossQ₂_eq`), since the passage of two words is the braiding of the ranges (`genMap_passage`).
So the hexagon equations and the unit law of the braiding, carried by the strict reading, give the cabling of the crossing in both variables (`crossQ₂_tensor`, `crossQ₂_empty`,
`crossQ₂_right`), the inputs `CrossTensor`, `CrossEmpty`, `CrossRight` of the zero-grade passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.Evaluation.Ordinary.ZeroGrade
open OrderedCoordinateMatrix

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal

attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear

variable (χ : K.ComponentDatum)

/-- The passage of two strand words is the braiding of the ranges. -/
theorem genMap_passage (W Y : Word Unit) :
    genMap (Φ := Φ) (A := .tensor W Y) (B := .tensor Y W)
      (Obj.ofMem (Φ.passage.c W Y) (Φ.passage.mem W Y)) =
      (β_ (strictWord Φ W) (strictWord Φ Y)).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change _ = (wordP (F₁ := F₁) W ⊗ₘ wordP (F₁ := F₁) Y) ≫ _
  rw [wordP_eq, wordP_eq, id_tensorHom_id]
  erw [Category.id_comp]
  rfl

/-- **The crossing of two strand words on a unit component is its braiding.** -/
theorem genQ_passage (W Y : Word Unit) :
    genQ K χ (A := .tensor W Y) (B := .tensor Y W) (Obj.ofMem (Φ.passage.c W Y) (Φ.passage.mem W Y)) =
      (β_ (wQ K χ W) (wQ K χ Y)).hom := by
  unfold genQ
  rw [genMap_passage]
  rfl

/-- **The crossing on the component with the extras is the reading of the braiding.** -/
theorem crossQ₂_eq (W Y : Word Unit) :
    crossQ₂ χ W Y = (toExtComponent χ).map (β_ (wQ K χ W) (wQ K χ Y)).hom := by
  unfold crossQ₂
  erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  rw [← genQ_passage]
  exact toExtComponent_genQ (Φ.passage.mem W Y)

/-- In the extended component, braiding `P ⊗ Q` past `R` braids `Q` past `R`, then `P` past `R`,
    between associators. -/
theorem toExtComponent_braiding_tensor_left (P Q R : K.Component χ) :
    (toExtComponent χ).map (β_ (P ⊗ Q) R).hom =
      (α_ ((toExtComponent χ).obj P) ((toExtComponent χ).obj Q) ((toExtComponent χ).obj R)).hom ≫
        ((toExtComponent χ).obj P ◁ (toExtComponent χ).map (β_ Q R).hom) ≫
        (α_ ((toExtComponent χ).obj P) ((toExtComponent χ).obj R) ((toExtComponent χ).obj Q)).inv ≫
        ((toExtComponent χ).map (β_ P R).hom ▷ (toExtComponent χ).obj Q) ≫
        (α_ ((toExtComponent χ).obj R) ((toExtComponent χ).obj P) ((toExtComponent χ).obj Q)).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, toExtComponent_associator_hom, toExtComponent_associator_hom,
    toExtComponent_associator_inv, toExtComponent_whiskerLeft, toExtComponent_whiskerRight]
  rfl

/-- In the extended component, braiding `P` past `Q ⊗ R` braids `P` past `Q`, then `P` past `R`,
    between associators. -/
theorem toExtComponent_braiding_tensor_right (P Q R : K.Component χ) :
    (toExtComponent χ).map (β_ P (Q ⊗ R)).hom =
      (α_ ((toExtComponent χ).obj P) ((toExtComponent χ).obj Q) ((toExtComponent χ).obj R)).inv ≫
        ((toExtComponent χ).map (β_ P Q).hom ▷ (toExtComponent χ).obj R) ≫
        (α_ ((toExtComponent χ).obj Q) ((toExtComponent χ).obj P) ((toExtComponent χ).obj R)).hom ≫
        ((toExtComponent χ).obj Q ◁ (toExtComponent χ).map (β_ P R).hom) ≫
        (α_ ((toExtComponent χ).obj Q) ((toExtComponent χ).obj R) ((toExtComponent χ).obj P)).inv := by
  rw [BraidedCategory.braiding_tensor_right_hom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, toExtComponent_associator_hom, toExtComponent_associator_inv,
    toExtComponent_associator_inv, toExtComponent_whiskerLeft, toExtComponent_whiskerRight]
  rfl

/-- In the extended component, the braiding of the unit past `P` is the left unitor followed by the
    inverse right unitor. -/
theorem toExtComponent_braiding_unit (P : K.Component χ) :
    (toExtComponent χ).map (β_ (𝟙_ (K.Component χ)) P).hom =
      (λ_ ((toExtComponent χ).obj P)).hom ≫ (ρ_ ((toExtComponent χ).obj P)).inv := by
  rw [braiding_tensorUnit_left, Functor.map_comp, toExtComponent_leftUnitor_hom,
    toExtComponent_rightUnitor_inv]
  rfl

/-- **The crossing of a tensor word**: the second factor crosses first (the hexagon). -/
theorem crossQ₂_tensor : CrossTensor (eQ₂ χ) (crossQ₂ χ) := by
  intro A B Y
  rw [crossQ₂_eq, crossQ₂_eq, crossQ₂_eq]
  refine (toExtComponent_braiding_tensor_left χ (wQ K χ A) (wQ K χ B) (wQ K χ Y)).trans ?_
  simp only [eQ₂, Iso.refl_hom, Iso.refl_inv]
  erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

/-- **The crossing of the empty word** is the composite of the unitors. -/
theorem crossQ₂_empty : CrossEmpty (e₀Q₂ χ) (crossQ₂ χ) := by
  intro Y
  rw [crossQ₂_eq]
  refine (toExtComponent_braiding_unit χ (wQ K χ Y)).trans ?_
  simp only [e₀Q₂, Iso.refl_hom, Iso.refl_inv]
  erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

/-- **The crossing into a tensor word**: the first factor is crossed first (the hexagon). -/
theorem crossQ₂_right : CrossRight (eQ₂ χ) (crossQ₂ χ) := by
  intro W Z X
  rw [crossQ₂_eq, crossQ₂_eq, crossQ₂_eq]
  refine (toExtComponent_braiding_tensor_right χ (wQ K χ W) (wQ K χ Z) (wQ K χ X)).trans ?_
  simp only [eQ₂, Iso.refl_hom, Iso.refl_inv]
  erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
