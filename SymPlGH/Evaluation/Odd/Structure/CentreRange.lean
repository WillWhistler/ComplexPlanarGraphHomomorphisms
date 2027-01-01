module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerCategory
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRanges

/-!
# The code of the centre of a vacuum, cut by a natural projection of the unit (Lemma 15.17)

Lemmas 15.16 and 15.17 (`Z` is the range of the twist-corrected centre projection of `B`; with the product
multiplied by `d_B^(1/2)` and the unit divided by `d_B^(1/2)`, `Z` is an actual even code; the diagram
`G := Z μ (Z ⊗ Z) μ^* Z` has one nonzero eigenvalue; the projection onto the crossed-central part satisfies
`Π(a·ℓ) = Z(a)·ℓ` for `ℓ` in the range).

For a vacuum `V` with its self-passage, `Z` its loop projection (the separability projection formed with the
self-passage), and a self-adjoint idempotent closed arrow `p` acting equally on both sides of `V`:

* on the loop projection: `(1 ◁ Z) m Z = (Z ⊗ Z) m` (`whiskerLeft_loopProj_mul`, the module law of Lemma 15.17), so the
  centre is closed under the product (`tensor_loopProj_mul`); the unit is fixed (`unit_loopProj`); the self-passage
  carries `Z` from one leg to the other (`whiskerLeft_loopProj_self`, `whiskerRight_loopProj_self`);
* on the cut `e = p · Z` (`cutCentre`): the same laws, the coproduct of a central element has central legs once one
  leg is central (`cutCentre_adjoint_mul`, when `e` is self-adjoint), and the diagram `G = e m^* (e ⊗ e) m e` is
  `d_B⁻¹ e` when the column `p · m^* (1 ⊗ Z) m` is `d_B⁻¹ p` (`cutCentre_G`);
* `VacuumPassage.centreRange`: **the code of the centre**, the range passage on the range of `e` with the product
  `√d_B (e ⊗ e) m e`, the unit `√d_B⁻¹ η p` and the self-passage `(e ⊗ e) s (e ⊗ e)`;
* `RangeFrobenius.mul_assoc_cut`, `unit_mul_cut`, `mul_unit_cut`, `frobenius_cut`: the laws of a range Frobenius
  algebra with the cut on the passive legs, and before scaling (`tensor_mul₀`, `mul₀_proj`, `unit₀_proj`,
  `mul₀_assoc_cut`, `unit₀_mul_cut`, `mul₀_unit_cut`, `mul₀_special`, `mul₀_frobenius_cut`), with the same names for
  a range passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace VacuumPassage

variable (V : VacuumPassage D)

/-! ### The loop projection of the regular bimodule -/

/-- **The module law of the loop projection** (Lemma 15.17: `Π(a·ℓ) = Z(a)·ℓ` for `ℓ` in the range): the projection
of a product with a central right factor is the product of the projection of the left factor. -/
theorem whiskerLeft_loopProj_mul :
    (V.obj ◁ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj =
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul := by
  have h := V.regular.left_loopProj_of_crossed V.regular.loopProj V.regular.loopProj_crossed
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  exact h

/-- **The centre is closed under the product.** -/
theorem tensor_loopProj_mul :
    (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj =
      (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul := by
  calc (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj
      = (V.regular.loopProj ▷ V.obj) ≫ ((V.obj ◁ V.regular.loopProj) ≫ V.mul ≫ V.regular.loopProj) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
    _ = (V.regular.loopProj ▷ V.obj) ≫ ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul) := by
        rw [V.whiskerLeft_loopProj_mul]
    _ = (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul := by
        rw [MonoidalCategory.tensorHom_def]
        simp only [← Category.assoc, ← comp_whiskerRight, V.regular.loopProj_idem]

/-- **The unit is central.** -/
theorem unit_loopProj : V.unit ≫ V.regular.loopProj = V.unit :=
  V.regular.comp_loopProj_of_crossed V.unit V.regular_unit_crossed

/-- **The self-passage carries the loop projection on the left leg to the right leg** (Lemma 15.17). -/
theorem whiskerLeft_loopProj_self :
    (V.obj ◁ V.regular.loopProj) ≫ V.self.map = V.self.map ≫ (V.regular.loopProj ▷ V.obj) :=
  V.regular.loopProj_passage

/-- **The self-passage carries the loop projection on the right leg to the left leg.** -/
theorem whiskerRight_loopProj_self :
    (V.regular.loopProj ▷ V.obj) ≫ V.self.map = V.self.map ≫ (V.obj ◁ V.regular.loopProj) := by
  have h := V.whiskerLeft_loopProj_self
  calc (V.regular.loopProj ▷ V.obj) ≫ V.self.map
      = (V.self.map ≫ V.self.map) ≫ (V.regular.loopProj ▷ V.obj) ≫ V.self.map := by
        rw [V.self_invol, Category.id_comp]
    _ = V.self.map ≫ ((V.obj ◁ V.regular.loopProj) ≫ V.self.map) ≫ V.self.map := by
        rw [h]; simp only [Category.assoc]
    _ = V.self.map ≫ (V.obj ◁ V.regular.loopProj) := by
        rw [Category.assoc, V.self_invol, Category.comp_id]

/-! ### The cut of the loop projection by a natural projection of the unit -/

variable {p : 𝟙_ C ⟶ 𝟙_ C}

/-- The action of a closed arrow moves to the front: `f ≫ p ≫ g = p ≫ f ≫ g`. -/
theorem comp_lact_comp {X Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) : f ≫ lact p Y ≫ g = lact p X ≫ f ≫ g := by
  rw [← Category.assoc, ← lact_natural p f, Category.assoc]

/-- **The centre projection cut by `p`**: `e = p · Z`. -/
def cutCentre (p : 𝟙_ C ⟶ 𝟙_ C) : V.obj ⟶ V.obj := lact p V.obj ≫ V.regular.loopProj

/-- The cut centre is the left action of `p` followed by the loop projection. -/
theorem cutCentre_eq : V.cutCentre p = lact p V.obj ≫ V.regular.loopProj := rfl

/-- For idempotent `p`, the left action of `p` fixes the cut centre. -/
theorem lact_cutCentre (hp : p ≫ p = p) : lact p V.obj ≫ V.cutCentre p = V.cutCentre p := by
  rw [cutCentre_eq, ← Category.assoc, lact_idem_of hp]

/-- The centre cut at an idempotent scalar `p` absorbs the left action of `p`. -/
theorem cutCentre_lact (hp : p ≫ p = p) : V.cutCentre p ≫ lact p V.obj = V.cutCentre p := by
  rw [cutCentre_eq, Category.assoc, ← lact_natural p V.regular.loopProj, ← Category.assoc, lact_idem_of hp]

/-- The centre cut at an idempotent scalar is idempotent. -/
theorem cutCentre_idem (hp : p ≫ p = p) : V.cutCentre p ≫ V.cutCentre p = V.cutCentre p := by
  rw [cutCentre_eq, Category.assoc, ← Category.assoc V.regular.loopProj, ← lact_natural p V.regular.loopProj,
    Category.assoc, V.regular.loopProj_idem, ← Category.assoc, lact_idem_of hp]

/-- The cut centre projection absorbs the right action of `p` when `p` acts equally on both sides of the host. -/
theorem ract_cutCentre (hp : p ≫ p = p) (hcomm : lact p V.obj = ract p V.obj) :
    ract p V.obj ≫ V.cutCentre p = V.cutCentre p := by
  rw [← hcomm, V.lact_cutCentre hp]

variable (hp : p ≫ p = p) (hcomm : lact p V.obj = ract p V.obj)
include hp hcomm

/-- Left whiskering a left action is the left action on the tensor. -/
theorem whiskerLeft_lact : V.obj ◁ lact p V.obj = lact p (V.obj ⊗ V.obj) := by
  rw [SymPlGH.Decision.Spaces.Pair.whiskerLeft_lact, ← hcomm, ← lact_tensor]

/-- The tensor square of the centre cut at `p` is the action of `p` followed by the tensor square
    of the loop projection. -/
theorem tensor_cutCentre :
    V.cutCentre p ⊗ₘ V.cutCentre p = lact p (V.obj ⊗ V.obj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) := by
  rw [cutCentre_eq, ← MonoidalCategory.tensorHom_comp_tensorHom, lact_tensorHom_of hp hcomm]

/-- The centre cut on the second factor is the action of `p` followed by the loop projection on
    that factor. -/
theorem whiskerLeft_cutCentre :
    V.obj ◁ V.cutCentre p = lact p (V.obj ⊗ V.obj) ≫ (V.obj ◁ V.regular.loopProj) := by
  rw [cutCentre_eq, MonoidalCategory.whiskerLeft_comp, V.whiskerLeft_lact hp hcomm]

/-- The module law cut by `p`: `(1 ◁ e) m e = (e ⊗ e) m`. -/
theorem whiskerLeft_cutCentre_mul :
    (V.obj ◁ V.cutCentre p) ≫ V.mul ≫ V.cutCentre p = (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul := by
  rw [V.whiskerLeft_cutCentre hp hcomm, V.tensor_cutCentre hp hcomm, cutCentre_eq]
  calc (lact p (V.obj ⊗ V.obj) ≫ (V.obj ◁ V.regular.loopProj)) ≫ V.mul ≫ lact p V.obj ≫ V.regular.loopProj
      = lact p (V.obj ⊗ V.obj) ≫ ((V.obj ◁ V.regular.loopProj) ≫ V.mul) ≫ lact p V.obj ≫ V.regular.loopProj := by
        simp only [Category.assoc]
    _ = lact p (V.obj ⊗ V.obj) ≫ lact p (V.obj ⊗ V.obj) ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul ≫
          V.regular.loopProj := by
        rw [comp_lact_comp]; simp only [Category.assoc]
    _ = lact p (V.obj ⊗ V.obj) ≫ ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul) := by
        rw [reassoc_of% (lact_idem_of hp (V.obj ⊗ V.obj)), V.whiskerLeft_loopProj_mul]
    _ = (lact p (V.obj ⊗ V.obj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj)) ≫ V.mul := by
        rw [Category.assoc]

/-- The centre cut by `p` is closed under the product: `(e ⊗ e) m e = (e ⊗ e) m`. -/
theorem tensor_cutCentre_mul :
    (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul ≫ V.cutCentre p = (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul := by
  rw [V.tensor_cutCentre hp hcomm, cutCentre_eq]
  calc (lact p (V.obj ⊗ V.obj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj)) ≫ V.mul ≫ lact p V.obj ≫
        V.regular.loopProj
      = lact p (V.obj ⊗ V.obj) ≫ ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul) ≫ lact p V.obj ≫
          V.regular.loopProj := by
        simp only [Category.assoc]
    _ = lact p (V.obj ⊗ V.obj) ≫ lact p (V.obj ⊗ V.obj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul ≫
          V.regular.loopProj := by
        rw [comp_lact_comp]; simp only [Category.assoc]
    _ = lact p (V.obj ⊗ V.obj) ≫ ((V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.mul) := by
        rw [reassoc_of% (lact_idem_of hp (V.obj ⊗ V.obj)), V.tensor_loopProj_mul]
    _ = (lact p (V.obj ⊗ V.obj) ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj)) ≫ V.mul := by
        rw [Category.assoc]

omit hcomm in
/-- The unit is fixed by the cut centre up to the cut: `η e = η p`. -/
theorem unit_cutCentre : V.unit ≫ V.cutCentre p = V.unit ≫ lact p V.obj := by
  rw [cutCentre_eq, ← Category.assoc, ← lact_natural p V.unit, Category.assoc, V.unit_loopProj]

/-- The self-passage commutes with the cut centre on both legs. -/
theorem tensor_cutCentre_self :
    (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.self.map = V.self.map ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) := by
  have h1 : (V.regular.loopProj ⊗ₘ V.regular.loopProj) ≫ V.self.map =
      V.self.map ≫ (V.regular.loopProj ⊗ₘ V.regular.loopProj) := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, V.whiskerLeft_loopProj_self, ← Category.assoc,
      V.whiskerRight_loopProj_self, Category.assoc, ← MonoidalCategory.whisker_exchange]
  rw [V.tensor_cutCentre hp hcomm, Category.assoc, h1, ← Category.assoc, lact_natural p V.self.map, Category.assoc]

/-- The cut centre is idempotent on both legs. -/
theorem tensor_cutCentre_idem :
    (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) = V.cutCentre p ⊗ₘ V.cutCentre p := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, V.cutCentre_idem hp]

set_option hygiene false in
local notation "𝔢" => V.cutCentre p

/-- The product of the centre before scaling reads its inputs on the centre: `((e ⊗ e) m) e = (e ⊗ e) m`. -/
theorem cutMul_cutCentre : ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ≫ 𝔢 = (𝔢 ⊗ₘ 𝔢) ≫ V.mul := by
  rw [Category.assoc, V.tensor_cutCentre_mul hp hcomm]

/-- The product of the centre with its right input passed back: `(X ⊗ e) = ((e ⊗ e) ⊗ e) (m ▷ 1)`. -/
theorem cutMul_tensor_cutCentre :
    (((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ▷ V.obj) ≫ (𝔢 ⊗ₘ 𝔢) = ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) ≫ (V.mul ▷ V.obj) := by
  rw [MonoidalCategory.whiskerRight_comp_tensorHom, V.cutMul_cutCentre hp hcomm,
    MonoidalCategory.tensorHom_comp_whiskerRight]

/-- **The associativity of the centre before scaling.** -/
theorem cutCentre_mul_assoc :
    (((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ▷ V.obj) ≫ (𝔢 ⊗ₘ 𝔢) ≫ V.mul =
      (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ ((𝔢 ⊗ₘ 𝔢) ≫ V.mul)) ≫ (𝔢 ⊗ₘ 𝔢) ≫ V.mul := by
  rw [← Category.assoc, V.cutMul_tensor_cutCentre hp hcomm, Category.assoc, V.mul_assoc,
    MonoidalCategory.associator_naturality_assoc, MonoidalCategory.whiskerLeft_comp_tensorHom_assoc,
    V.cutMul_cutCentre hp hcomm, ← MonoidalCategory.tensorHom_comp_whiskerLeft, Category.assoc]

/-- The unit of the centre before scaling is fixed by the cut centre: `(η p) e = η p`. -/
theorem cutUnit_cutCentre : (V.unit ≫ lact p V.obj) ≫ 𝔢 = V.unit ≫ lact p V.obj := by
  rw [Category.assoc, V.lact_cutCentre hp, V.unit_cutCentre hp]

/-- **The left unit law of the centre before scaling.** -/
theorem cutCentre_unit_mul :
    (λ_ V.obj).inv ≫ ((V.unit ≫ lact p V.obj) ▷ V.obj) ≫ (𝔢 ⊗ₘ 𝔢) ≫ V.mul = 𝔢 := by
  have hu : (λ_ V.obj).inv ≫ (V.unit ▷ V.obj) ≫ V.mul = 𝟙 V.obj := V.unit_mul
  rw [MonoidalCategory.whiskerRight_comp_tensorHom_assoc, V.cutUnit_cutCentre hp hcomm,
    MonoidalCategory.leftUnitor_inv_comp_tensorHom_assoc, comp_whiskerRight, ← lact_tensor]
  simp only [Category.assoc]
  rw [lact_natural p V.mul, reassoc_of% hu, V.cutCentre_lact hp]

/-- **The right unit law of the centre before scaling.** -/
theorem cutCentre_mul_unit :
    (ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ lact p V.obj)) ≫ (𝔢 ⊗ₘ 𝔢) ≫ V.mul = 𝔢 := by
  rw [MonoidalCategory.whiskerLeft_comp_tensorHom_assoc, V.cutUnit_cutCentre hp hcomm,
    MonoidalCategory.rightUnitor_inv_comp_tensorHom_assoc, MonoidalCategory.whiskerLeft_comp,
    V.whiskerLeft_lact hp hcomm]
  have hu : (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.mul = 𝟙 V.obj := V.mul_unit
  calc 𝔢 ≫ (ρ_ V.obj).inv ≫ ((V.obj ◁ V.unit) ≫ lact p (V.obj ⊗ V.obj)) ≫ V.mul
      = 𝔢 ≫ ((ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ V.mul) ≫ lact p V.obj := by
        rw [Category.assoc, lact_natural p V.mul]; simp only [Category.assoc]
    _ = 𝔢 := by rw [hu, Category.id_comp, V.cutCentre_lact hp]

/-- The self-passage of the centre absorbs the cut on its output. -/
theorem cutSelf_eq : (𝔢 ⊗ₘ 𝔢) ≫ V.self.map ≫ (𝔢 ⊗ₘ 𝔢) = (𝔢 ⊗ₘ 𝔢) ≫ V.self.map := by
  rw [← V.tensor_cutCentre_self hp hcomm, reassoc_of% (V.tensor_cutCentre_idem hp hcomm)]

/-- **The unit flip of the centre before scaling.** -/
theorem cutCentre_self_unit :
    (λ_ V.obj).inv ≫ ((V.unit ≫ lact p V.obj) ▷ V.obj) ≫ (𝔢 ⊗ₘ 𝔢) ≫ V.self.map =
      𝔢 ≫ (ρ_ V.obj).inv ≫ (V.obj ◁ (V.unit ≫ lact p V.obj)) := by
  rw [MonoidalCategory.whiskerRight_comp_tensorHom_assoc, V.cutUnit_cutCentre hp hcomm,
    MonoidalCategory.leftUnitor_inv_comp_tensorHom_assoc, comp_whiskerRight, ← lact_tensor,
    MonoidalCategory.whiskerLeft_comp, V.whiskerLeft_lact hp hcomm]
  have hu : (λ_ V.obj).inv ≫ (V.unit ▷ V.obj) ≫ V.self.map = (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) := V.self_unit
  calc 𝔢 ≫ (λ_ V.obj).inv ≫ ((V.unit ▷ V.obj) ≫ lact p (V.obj ⊗ V.obj)) ≫ V.self.map
      = 𝔢 ≫ ((λ_ V.obj).inv ≫ (V.unit ▷ V.obj) ≫ V.self.map) ≫ lact p (V.obj ⊗ V.obj) := by
        rw [Category.assoc, lact_natural p V.self.map]; simp only [Category.assoc]
    _ = 𝔢 ≫ (ρ_ V.obj).inv ≫ (V.obj ◁ V.unit) ≫ lact p (V.obj ⊗ V.obj) := by
        rw [hu]; simp only [Category.assoc]

/-! #### Pushing the cut on three legs through the structure maps -/

/-- The cut on three legs moves through the associator. -/
theorem cut3_assoc :
    ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) ≫ (α_ V.obj V.obj V.obj).hom = (α_ V.obj V.obj V.obj).hom ≫ (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢)) :=
  MonoidalCategory.associator_naturality _ _ _

/-- The threefold tensor power of the cut commutes with the inverse associator. -/
theorem cut3_assoc_inv :
    (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢)) ≫ (α_ V.obj V.obj V.obj).inv = (α_ V.obj V.obj V.obj).inv ≫ ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) :=
  MonoidalCategory.associator_inv_naturality _ _ _

/-- The cut on three legs moves through the self-passage on the first two legs. -/
theorem cut3_self :
    ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) ≫ (V.self.map ▷ V.obj) = (V.self.map ▷ V.obj) ≫ ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) := by
  rw [MonoidalCategory.tensorHom_comp_whiskerRight, V.tensor_cutCentre_self hp hcomm,
    ← MonoidalCategory.whiskerRight_comp_tensorHom]

/-- The cut on three legs moves through the self-passage on the last two legs. -/
theorem cut3_self' :
    (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢)) ≫ (V.obj ◁ V.self.map) = (V.obj ◁ V.self.map) ≫ (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢)) := by
  rw [MonoidalCategory.tensorHom_comp_whiskerLeft, V.tensor_cutCentre_self hp hcomm,
    ← MonoidalCategory.whiskerLeft_comp_tensorHom]

/-- The cut on the last two legs, then the reassociation and the cut on the first two legs, is the cut on three legs.
-/
theorem cut_middle_assoc_inv :
    (V.obj ◁ (𝔢 ⊗ₘ 𝔢)) ≫ (α_ V.obj V.obj V.obj).inv ≫ ((𝔢 ⊗ₘ 𝔢) ▷ V.obj) =
      (α_ V.obj V.obj V.obj).inv ≫ ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) := by
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.associator_inv_naturality_assoc,
    MonoidalCategory.tensorHom_comp_whiskerRight, MonoidalCategory.id_tensorHom,
    MonoidalCategory.whiskerLeft_comp_tensorHom, V.cutCentre_idem hp]

/-- The cut on three legs absorbs the cut on the first two legs. -/
theorem cut3_absorb : ((𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢) ≫ ((𝔢 ⊗ₘ 𝔢) ▷ V.obj) = (𝔢 ⊗ₘ 𝔢) ⊗ₘ 𝔢 := by
  rw [MonoidalCategory.tensorHom_comp_whiskerRight, V.tensor_cutCentre_idem hp hcomm]

/-- The cut on three legs absorbs the cut on the last two legs. -/
theorem cut3_absorb' : (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢)) ≫ (V.obj ◁ (𝔢 ⊗ₘ 𝔢)) = 𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢) := by
  rw [MonoidalCategory.tensorHom_comp_whiskerLeft, V.tensor_cutCentre_idem hp hcomm]

/-- The cut on the first two legs passes the self-passage on them. -/
theorem whiskerRight_cut_self :
    ((𝔢 ⊗ₘ 𝔢) ▷ V.obj) ≫ (V.self.map ▷ V.obj) = (V.self.map ▷ V.obj) ≫ ((𝔢 ⊗ₘ 𝔢) ▷ V.obj) := by
  rw [← comp_whiskerRight, V.tensor_cutCentre_self hp hcomm, comp_whiskerRight]

/-- The cut on the last two legs passes the self-passage on them. -/
theorem whiskerLeft_cut_self :
    (V.obj ◁ (𝔢 ⊗ₘ 𝔢)) ≫ (V.obj ◁ V.self.map) = (V.obj ◁ V.self.map) ≫ (V.obj ◁ (𝔢 ⊗ₘ 𝔢)) := by
  rw [← MonoidalCategory.whiskerLeft_comp, V.tensor_cutCentre_self hp hcomm, MonoidalCategory.whiskerLeft_comp]

/-- The cut on the first two legs moves through the associator onto three legs after the cut on the last two. -/
theorem whiskerRight_cut_assoc_cut :
    ((𝔢 ⊗ₘ 𝔢) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ (𝔢 ⊗ₘ 𝔢)) =
      (α_ V.obj V.obj V.obj).hom ≫ (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢)) := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.associator_naturality_assoc,
    MonoidalCategory.tensorHom_comp_whiskerLeft, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
    V.cutCentre_idem hp]

/-- **The product of the centre is natural for its self-passage, before scaling.** -/
theorem cutCentre_self_mul :
    (((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ▷ V.obj) ≫ ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) =
      (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map)) ≫ (α_ V.obj V.obj V.obj).inv ≫
        (((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ ((𝔢 ⊗ₘ 𝔢) ≫ V.mul)) := by
  have hsm : (V.mul ▷ V.obj) ≫ V.self.map = (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map) ≫
      (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.mul) :=
    V.self_mul
  rw [← Category.assoc, V.cutMul_tensor_cutCentre hp hcomm, Category.assoc, hsm]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (V.cut3_assoc hp hcomm), reassoc_of% (V.cut3_self' hp hcomm),
    reassoc_of% (V.cut3_assoc_inv hp hcomm), reassoc_of% (V.cut3_self hp hcomm),
    reassoc_of% (V.cut3_assoc hp hcomm), reassoc_of% (V.whiskerLeft_cut_self hp hcomm),
    reassoc_of% (V.cut_middle_assoc_inv hp hcomm), reassoc_of% (V.cut3_self hp hcomm),
    reassoc_of% (V.cut3_assoc hp hcomm), reassoc_of% (V.cut3_absorb' hp hcomm)]

/-- **The braid relation of the self-passage of the centre, before scaling.** -/
theorem cutCentre_self_braid :
    (((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map)) ≫
        (α_ V.obj V.obj V.obj).inv ≫ (((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom =
      (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map)) ≫ (α_ V.obj V.obj V.obj).inv ≫
        (((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫
          (V.obj ◁ ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map)) := by
  have hb : (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map) ≫ (α_ V.obj V.obj V.obj).inv ≫
      (V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom =
    (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.self.map ▷ V.obj) ≫
      (α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map) := V.self_braid
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  -- the left side: push the cuts to the end
  rw [reassoc_of% (V.whiskerRight_cut_self hp hcomm), reassoc_of% (V.whiskerRight_cut_assoc_cut hp hcomm),
    reassoc_of% (V.cut3_self' hp hcomm), reassoc_of% (V.cut3_assoc_inv hp hcomm),
    reassoc_of% (V.cut3_absorb hp hcomm), reassoc_of% (V.cut3_self hp hcomm), V.cut3_assoc hp hcomm]
  -- the right side
  rw [reassoc_of% (V.whiskerLeft_cut_self hp hcomm), reassoc_of% (V.cut_middle_assoc_inv hp hcomm),
    reassoc_of% (V.cut3_self hp hcomm), reassoc_of% (V.cut3_assoc hp hcomm),
    reassoc_of% (V.cut3_absorb' hp hcomm), V.cut3_self' hp hcomm]
  simp only [← Category.assoc]
  rw [show (((((V.self.map ▷ V.obj) ≫ (α_ V.obj V.obj V.obj).hom) ≫ (V.obj ◁ V.self.map)) ≫
      (α_ V.obj V.obj V.obj).inv) ≫ (V.self.map ▷ V.obj)) ≫ (α_ V.obj V.obj V.obj).hom =
    (((((α_ V.obj V.obj V.obj).hom ≫ (V.obj ◁ V.self.map)) ≫ (α_ V.obj V.obj V.obj).inv) ≫
      (V.self.map ▷ V.obj)) ≫ (α_ V.obj V.obj V.obj).hom) ≫ (V.obj ◁ V.self.map) by
    simp only [Category.assoc]; exact hb]

variable (hZ : D.adjoint (V.cutCentre p) = V.cutCentre p)
include hZ

omit hcomm in
/-- The tensor square of the centre cut is self-adjoint. -/
theorem adjoint_tensor_cutCentre :
    D.adjoint (V.cutCentre p ⊗ₘ V.cutCentre p) = V.cutCentre p ⊗ₘ V.cutCentre p := by
  rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, hZ,
    ← MonoidalCategory.whisker_exchange]

/-- **The coproduct of a central element has central legs** once one leg is central: `m^* (e ⊗ e) = e m^* (1 ◁ e)`,
the adjoint of the cut module law. -/
theorem adjoint_mul_tensor_cutCentre :
    D.adjoint V.mul ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) =
      V.cutCentre p ≫ D.adjoint V.mul ≫ (V.obj ◁ V.cutCentre p) := by
  have h := congrArg D.adjoint (V.whiskerLeft_cutCentre_mul hp hcomm)
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerLeft, hZ,
    V.adjoint_tensor_cutCentre hp hZ, Category.assoc] at h
  exact h.symm

/-- The coproduct cut on both legs is cut on its input: `m^* (e ⊗ e) = e m^* (e ⊗ e)`. -/
theorem adjoint_mul_tensor_cutCentre' :
    D.adjoint V.mul ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) =
      V.cutCentre p ≫ D.adjoint V.mul ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) := by
  rw [V.adjoint_mul_tensor_cutCentre hp hcomm hZ, reassoc_of% (V.cutCentre_idem hp)]

/-- **The diagram `G` of the centre is `d_B⁻¹ e`** (Lemma 15.17: `G` has the eigenvalue `1/d` on the unit of a
graded-simple block of dimension `d`, and every block has dimension `d_B`), from the column
`p · m^* (1 ⊗ Z) m = d_B⁻¹ p`
of one block dimension. -/
theorem cutCentre_G {dB : ℂ}
    (hcol : lact p V.obj ≫ (D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul) = dB • lact p V.obj) :
    V.cutCentre p ≫ D.adjoint V.mul ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul ≫ V.cutCentre p =
      dB • V.cutCentre p := by
  rw [reassoc_of% (V.adjoint_mul_tensor_cutCentre hp hcomm hZ), reassoc_of% (V.cutCentre_idem hp),
    V.whiskerLeft_cutCentre hp hcomm, Category.assoc, comp_lact_comp]
  calc V.cutCentre p ≫ lact p V.obj ≫ D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul ≫ V.cutCentre p
      = V.cutCentre p ≫ (lact p V.obj ≫ (D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul)) ≫
          V.cutCentre p := by
        simp only [Category.assoc]
    _ = dB • V.cutCentre p := by
        rw [hcol, Linear.smul_comp, Linear.comp_smul, reassoc_of% (V.cutCentre_lact hp), V.cutCentre_idem hp]

/-- **The special law of the centre before scaling**: `((e ⊗ e) m)^* (e ⊗ e) m = d_B⁻¹ e`. -/
theorem cutCentre_special {dB : ℂ}
    (hcol : lact p V.obj ≫ (D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul) = dB • lact p V.obj) :
    D.adjoint ((V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul) ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul =
      dB • V.cutCentre p := by
  rw [D.adjoint_comp, V.adjoint_tensor_cutCentre hp hZ, Category.assoc,
    reassoc_of% (V.tensor_cutCentre_idem hp hcomm), ← V.tensor_cutCentre_mul hp hcomm,
    reassoc_of% (V.adjoint_mul_tensor_cutCentre' hp hcomm hZ)]
  exact V.cutCentre_G hp hcomm hZ hcol

/-- **The Frobenius law of the centre before scaling.** -/
theorem cutCentre_frobenius :
    (V.obj ◁ D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.mul)) ≫ (α_ V.obj V.obj V.obj).inv ≫ (((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ▷ V.obj) =
      ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ≫ D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) := by
  have hadj : D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) = D.adjoint V.mul ≫ (𝔢 ⊗ₘ 𝔢) := by
    rw [D.adjoint_comp, V.adjoint_tensor_cutCentre hp hZ]
  have hfrob : (V.obj ◁ D.adjoint V.mul) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) =
      V.mul ≫ D.adjoint V.mul := V.frobenius
  rw [hadj]
  calc (V.obj ◁ (D.adjoint V.mul ≫ (𝔢 ⊗ₘ 𝔢))) ≫ (α_ V.obj V.obj V.obj).inv ≫ (((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ▷ V.obj)
      = (V.obj ◁ D.adjoint V.mul) ≫ ((V.obj ◁ (𝔢 ⊗ₘ 𝔢)) ≫ (α_ V.obj V.obj V.obj).inv ≫ ((𝔢 ⊗ₘ 𝔢) ▷ V.obj)) ≫
          (V.mul ▷ V.obj) := by
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = ((V.obj ◁ D.adjoint V.mul) ≫ (𝔢 ⊗ₘ (𝔢 ⊗ₘ 𝔢))) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) := by
        rw [V.cut_middle_assoc_inv hp hcomm, ← V.cut3_assoc_inv hp hcomm]; simp only [Category.assoc]
    _ = (𝔢 ⊗ₘ (𝔢 ≫ D.adjoint V.mul ≫ (V.obj ◁ 𝔢))) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj) := by
        rw [MonoidalCategory.whiskerLeft_comp_tensorHom, V.adjoint_mul_tensor_cutCentre hp hcomm hZ]
    _ = (𝔢 ⊗ₘ 𝔢) ≫ (V.obj ◁ D.adjoint V.mul) ≫ ((V.obj ◁ V.obj ◁ 𝔢) ≫ (α_ V.obj V.obj V.obj).inv) ≫
          (V.mul ▷ V.obj) := by
        rw [← MonoidalCategory.tensorHom_comp_whiskerLeft, MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = (𝔢 ⊗ₘ 𝔢) ≫ ((V.obj ◁ D.adjoint V.mul) ≫ (α_ V.obj V.obj V.obj).inv ≫ (V.mul ▷ V.obj)) ≫
          (V.obj ◁ 𝔢) := by
        rw [MonoidalCategory.associator_inv_naturality_right, Category.assoc,
          MonoidalCategory.whisker_exchange]
        simp only [Category.assoc]
    _ = ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) ≫ D.adjoint V.mul ≫ (𝔢 ⊗ₘ 𝔢) := by
        rw [hfrob, V.adjoint_mul_tensor_cutCentre hp hcomm hZ, ← Category.assoc ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) 𝔢,
          V.cutMul_cutCentre hp hcomm]
        simp only [Category.assoc]

/-- **The self-passage of the centre is unitary on its range, before scaling.** -/
theorem cutCentre_self_unitary :
    ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) ≫ D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) = 𝔢 ⊗ₘ 𝔢 := by
  rw [D.adjoint_comp, V.self_adjoint, V.adjoint_tensor_cutCentre hp hZ, Category.assoc,
    reassoc_of% V.self_invol, V.tensor_cutCentre_idem hp hcomm]

/-- **The self-passage of the centre is self-adjoint, before scaling.** -/
theorem cutCentre_self_adjoint :
    D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.self.map) = (𝔢 ⊗ₘ 𝔢) ≫ V.self.map := by
  rw [D.adjoint_comp, V.self_adjoint, V.adjoint_tensor_cutCentre hp hZ, V.tensor_cutCentre_self hp hcomm]

/-! #### The code of the centre -/

variable (dB : ℕ) (hdB : 0 < dB)
  (hcol : lact p V.obj ≫ (D.adjoint V.mul ≫ (V.obj ◁ V.regular.loopProj) ≫ V.mul) = ((dB : ℂ))⁻¹ • lact p V.obj)

omit hZ hcomm hp in
/-- The scalar `√d_B` is real. -/
theorem sqrt_scale_conj : (starRingEnd ℂ) ((Real.sqrt dB : ℝ) : ℂ) = ((Real.sqrt dB : ℝ) : ℂ) :=
  Complex.conj_ofReal _

omit hZ hcomm hp in
/-- The square of `√d_B` is `d_B`. -/
theorem sqrt_scale_mul_self : ((Real.sqrt dB : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) = (dB : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg dB), Complex.ofReal_natCast]

include hdB in
omit hZ hcomm hp in
/-- The square root of the block dimension is nonzero. -/
theorem sqrt_scale_ne : ((Real.sqrt dB : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdB)).ne'

include hdB hcol in
/-- **The code of the centre** (Lemma 15.17): the range passage on the range of the centre projection cut by `p`, with
the
product `√d_B (e ⊗ e) m e`, the unit `√d_B⁻¹ η p` and the self-passage `(e ⊗ e) s (e ⊗ e)`. -/
def centreRange : RangePassage D V.obj where
  e := 𝔢
  e_idem := V.cutCentre_idem hp
  e_adj := hZ
  mul := ((Real.sqrt dB : ℝ) : ℂ) • ((𝔢 ⊗ₘ 𝔢) ≫ V.mul ≫ 𝔢)
  mul_supp := by
    rw [Linear.smul_comp, Linear.comp_smul, V.tensor_cutCentre_mul hp hcomm, Category.assoc,
      reassoc_of% (V.tensor_cutCentre_idem hp hcomm), V.tensor_cutCentre_mul hp hcomm]
  unit := (((Real.sqrt dB : ℝ) : ℂ))⁻¹ • (V.unit ≫ lact p V.obj)
  unit_supp := by rw [Linear.smul_comp, V.cutUnit_cutCentre hp hcomm]
  self := (𝔢 ⊗ₘ 𝔢) ≫ V.self.map ≫ (𝔢 ⊗ₘ 𝔢)
  self_supp := by
    rw [V.cutSelf_eq hp hcomm, Category.assoc, reassoc_of% (V.tensor_cutCentre_idem hp hcomm),
      V.cutSelf_eq hp hcomm]
  mul_assoc := by
    rw [V.tensor_cutCentre_mul hp hcomm]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
    rw [V.cutCentre_mul_assoc hp hcomm]
  unit_mul := by
    rw [V.tensor_cutCentre_mul hp hcomm]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ (sqrt_scale_ne dB hdB), one_smul]
    exact V.cutCentre_unit_mul hp hcomm
  mul_unit := by
    rw [V.tensor_cutCentre_mul hp hcomm]
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ (sqrt_scale_ne dB hdB), one_smul]
    exact V.cutCentre_mul_unit hp hcomm
  special := by
    have hadj : D.adjoint (((Real.sqrt dB : ℝ) : ℂ) • ((𝔢 ⊗ₘ 𝔢) ≫ V.mul)) =
        (starRingEnd ℂ) ((Real.sqrt dB : ℝ) : ℂ) • D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) :=
      LinearMap.map_smulₛₗ _ _ _
    rw [V.tensor_cutCentre_mul hp hcomm, hadj]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, sqrt_scale_conj dB, sqrt_scale_mul_self dB]
    rw [V.cutCentre_special hp hcomm hZ hcol, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdB.ne'), one_smul]
  frobenius := by
    have hadj : D.adjoint (((Real.sqrt dB : ℝ) : ℂ) • ((𝔢 ⊗ₘ 𝔢) ≫ V.mul)) =
        (starRingEnd ℂ) ((Real.sqrt dB : ℝ) : ℂ) • D.adjoint ((𝔢 ⊗ₘ 𝔢) ≫ V.mul) :=
      LinearMap.map_smulₛₗ _ _ _
    rw [V.tensor_cutCentre_mul hp hcomm, hadj]
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, smul_smul, sqrt_scale_conj dB, sqrt_scale_mul_self dB]
    rw [V.cutCentre_frobenius hp hcomm hZ]
  self_unitary := by
    rw [V.cutSelf_eq hp hcomm, V.cutCentre_self_unitary hp hcomm hZ]
  self_adjoint := by
    rw [V.cutSelf_eq hp hcomm, V.cutCentre_self_adjoint hp hcomm hZ]
  self_mul := by
    rw [V.tensor_cutCentre_mul hp hcomm, V.cutSelf_eq hp hcomm]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
    rw [V.cutCentre_self_mul hp hcomm]
  self_unit := by
    rw [V.cutSelf_eq hp hcomm]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
    rw [V.cutCentre_self_unit hp hcomm]
  self_braid := by
    rw [V.cutSelf_eq hp hcomm]
    exact V.cutCentre_self_braid hp hcomm

/-- The projection of the centre range is the cut centre. -/
theorem centreRange_e : (V.centreRange hp hcomm hZ dB hdB hcol).e = V.cutCentre p := rfl

/-- The multiplication of the centre range is the scaled cut multiplication. -/
theorem centreRange_mul : (V.centreRange hp hcomm hZ dB hdB hcol).mul =
    ((Real.sqrt dB : ℝ) : ℂ) • ((V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.mul ≫ V.cutCentre p) := rfl

/-- The unit of the centre range is the scaled cut unit. -/
theorem centreRange_unit : (V.centreRange hp hcomm hZ dB hdB hcol).unit =
    (((Real.sqrt dB : ℝ) : ℂ))⁻¹ • (V.unit ≫ lact p V.obj) := rfl

/-- The self-crossing of the centre range is the cut self-crossing. -/
theorem centreRange_self : (V.centreRange hp hcomm hZ dB hdB hcol).self =
    (V.cutCentre p ⊗ₘ V.cutCentre p) ≫ V.self.map ≫ (V.cutCentre p ⊗ₘ V.cutCentre p) := rfl

/-- The product of the code of the centre for a product scaled by `k`: `√d_B k` times the cut unscaled product. -/
theorem centreRange_mul_scaled {k : ℂ} {m₀ : V.obj ⊗ V.obj ⟶ V.obj} (hm : V.mul = k • m₀) :
    (V.centreRange hp hcomm hZ dB hdB hcol).mul =
      (((Real.sqrt dB : ℝ) : ℂ) * k) • ((V.cutCentre p ⊗ₘ V.cutCentre p) ≫ m₀ ≫ V.cutCentre p) := by
  rw [centreRange_mul, hm, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- The unit of the code of the centre for a unit scaled by `k`: `k / √d_B` times the cut unscaled unit. -/
theorem centreRange_unit_scaled {k : ℂ} {u₀ : 𝟙_ C ⟶ V.obj} (hu : V.unit = k • u₀) :
    (V.centreRange hp hcomm hZ dB hdB hcol).unit = ((((Real.sqrt dB : ℝ) : ℂ))⁻¹ * k) • (u₀ ≫ lact p V.obj) := by
  rw [centreRange_unit, hu, Linear.smul_comp, smul_smul]

end VacuumPassage

/-! ### The laws of a range passage with cut passive legs, and before scaling -/

/-- A multiple on the left leg of a tensor product of maps is the multiple of the tensor product. -/
theorem smul_tensorHom_left {X Y X' Y' : C} (c : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]

/-- A multiple on the right leg of a tensor product of maps is the multiple of the tensor product. -/
theorem smul_tensorHom_right {X Y X' Y' : C} (c : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]

/-- A nonzero multiple cancels. -/
theorem smul_cancel_left {X Y : C} {c : ℂ} (hc : c ≠ 0) {f g : X ⟶ Y} (h : c • f = c • g) : f = g := by
  have e := congrArg (c⁻¹ • ·) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using e

namespace RangeFrobenius

variable {H : C} (B : RangeFrobenius D H)

/-- **The associativity with the cut on the passive legs**: `(m ⊗ e) m = α (e ⊗ m) m`. -/
theorem mul_assoc_cut : (B.mul ⊗ₘ B.e) ≫ B.mul = (α_ H H H).hom ≫ (B.e ⊗ₘ B.mul) ≫ B.mul := by
  rw [MonoidalCategory.tensorHom_def B.mul B.e, Category.assoc, B.whiskerLeft_mul,
    MonoidalCategory.tensorHom_def' B.e B.mul, Category.assoc, B.whiskerRight_mul, B.mul_assoc]

/-- **The left unit law with the cut on the passive leg**: `λ⁻¹ (η ⊗ e) m = e`. -/
theorem unit_mul_cut : (λ_ H).inv ≫ (B.unit ⊗ₘ B.e) ≫ B.mul = B.e := by
  rw [MonoidalCategory.tensorHom_def B.unit B.e, Category.assoc, B.whiskerLeft_mul, B.unit_mul]

/-- **The right unit law with the cut on the passive leg**: `ρ⁻¹ (e ⊗ η) m = e`. -/
theorem mul_unit_cut : (ρ_ H).inv ≫ (B.e ⊗ₘ B.unit) ≫ B.mul = B.e := by
  rw [MonoidalCategory.tensorHom_def' B.e B.unit, Category.assoc, B.whiskerRight_mul, B.mul_unit]

/-- **The Frobenius law with the cut on the passive legs**: `(e ⊗ m^*) α⁻¹ (m ⊗ e) = m m^*`. -/
theorem frobenius_cut :
    (B.e ⊗ₘ D.adjoint B.mul) ≫ (α_ H H H).inv ≫ (B.mul ⊗ₘ B.e) = B.mul ≫ D.adjoint B.mul := by
  calc (B.e ⊗ₘ D.adjoint B.mul) ≫ (α_ H H H).inv ≫ (B.mul ⊗ₘ B.e)
      = (H ◁ D.adjoint B.mul) ≫ ((B.e ▷ (H ⊗ H)) ≫ (α_ H H H).inv) ≫ (B.mul ▷ H) ≫ (H ◁ B.e) := by
        rw [MonoidalCategory.tensorHom_def' B.e (D.adjoint B.mul), MonoidalCategory.tensorHom_def B.mul B.e]
        simp only [Category.assoc]
    _ = (H ◁ D.adjoint B.mul) ≫ (α_ H H H).inv ≫ (((B.e ▷ H) ≫ B.mul) ▷ H) ≫ (H ◁ B.e) := by
        rw [MonoidalCategory.associator_inv_naturality_left, MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
    _ = B.mul ≫ D.adjoint B.mul := by
        rw [B.whiskerRight_mul, reassoc_of% B.frobenius, B.adjoint_mul_whiskerLeft]

section Unscaled

variable {B} {mu : H ⊗ H ⟶ H} {u : 𝟙_ C ⟶ H} {a b : ℂ} (hmul : B.mul = a • mu) (hunit : B.unit = b • u)
  (hab : a * b = 1)

include hab in
/-- The left normalizing scalar is nonzero. -/
theorem scale_ne_left : a ≠ 0 := left_ne_zero_of_mul_eq_one hab

include hab in
/-- The right normalizing scalar is nonzero. -/
theorem scale_ne_right : b ≠ 0 := right_ne_zero_of_mul_eq_one hab

include hmul hab in
/-- Before scaling, the product reads its inputs on the range: `(e ⊗ e) m₀ = m₀`. -/
theorem tensor_mul₀ : (B.e ⊗ₘ B.e) ≫ mu = mu := by
  have h := B.tensor_mul
  rw [hmul, Linear.comp_smul] at h
  exact smul_cancel_left (scale_ne_left hab) h

include hmul hab in
/-- Before scaling, the product lands in the range: `m₀ e = m₀`. -/
theorem mul₀_proj : mu ≫ B.e = mu := by
  have h := B.mul_proj
  rw [hmul, Linear.smul_comp] at h
  exact smul_cancel_left (scale_ne_left hab) h

include hunit hab in
/-- Before scaling, the unit lands in the range: `η₀ e = η₀`. -/
theorem unit₀_proj : u ≫ B.e = u := by
  have h := B.unit_supp
  rw [hunit, Linear.smul_comp] at h
  exact smul_cancel_left (scale_ne_right hab) h

include hmul hab in
/-- **The associativity before scaling**, with the cut on the passive legs. -/
theorem mul₀_assoc_cut : (mu ⊗ₘ B.e) ≫ mu = (α_ H H H).hom ≫ (B.e ⊗ₘ mu) ≫ mu := by
  have h := B.mul_assoc_cut
  rw [hmul, smul_tensorHom_left, smul_tensorHom_right] at h
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at h
  exact smul_cancel_left (mul_ne_zero (scale_ne_left hab) (scale_ne_left hab)) h

include hmul hunit hab in
/-- **The left unit law before scaling**, with the cut on the passive leg. -/
theorem unit₀_mul_cut : (λ_ H).inv ≫ (u ⊗ₘ B.e) ≫ mu = B.e := by
  have h := B.unit_mul_cut
  rw [hmul, hunit, smul_tensorHom_left] at h
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, hab, one_smul] at h
  exact h

include hmul hunit hab in
/-- **The right unit law before scaling**, with the cut on the passive leg. -/
theorem mul₀_unit_cut : (ρ_ H).inv ≫ (B.e ⊗ₘ u) ≫ mu = B.e := by
  have h := B.mul_unit_cut
  rw [hmul, hunit, smul_tensorHom_right] at h
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, hab, one_smul] at h
  exact h

include hmul hab in
/-- **The special law before scaling**: `m₀^* m₀ = |a|⁻² e`. -/
theorem mul₀_special : D.adjoint mu ≫ mu = ((starRingEnd ℂ) a * a)⁻¹ • B.e := by
  have h := B.special
  have hadj : D.adjoint (a • mu) = (starRingEnd ℂ) a • D.adjoint mu := LinearMap.map_smulₛₗ _ _ _
  rw [hmul, hadj, Linear.smul_comp, Linear.comp_smul, smul_smul] at h
  have hne : (starRingEnd ℂ) a * a ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (scale_ne_left hab)) (scale_ne_left hab)
  rw [← h, smul_smul, inv_mul_cancel₀ hne, one_smul]

include hmul hab in
/-- **The Frobenius law before scaling**, with the cut on the passive legs. -/
theorem mul₀_frobenius_cut :
    (B.e ⊗ₘ D.adjoint mu) ≫ (α_ H H H).inv ≫ (mu ⊗ₘ B.e) = mu ≫ D.adjoint mu := by
  have h := B.frobenius_cut
  have hadj : D.adjoint (a • mu) = (starRingEnd ℂ) a • D.adjoint mu := LinearMap.map_smulₛₗ _ _ _
  rw [hmul, hadj, smul_tensorHom_right, smul_tensorHom_left] at h
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm ((starRingEnd ℂ) a) a] at h
  have hne : a * (starRingEnd ℂ) a ≠ 0 :=
    mul_ne_zero (scale_ne_left hab) ((map_ne_zero _).mpr (scale_ne_left hab))
  exact smul_cancel_left hne h

end Unscaled

end RangeFrobenius

/-! ### The same laws for a range passage -/

namespace RangePassage

variable {H : C} (B : RangePassage D H)

/-- The associativity of a range passage with the cut on the passive legs (`RangeFrobenius.mul_assoc_cut`). -/
theorem mul_assoc_cut : (B.mul ⊗ₘ B.e) ≫ B.mul = (α_ H H H).hom ≫ (B.e ⊗ₘ B.mul) ≫ B.mul :=
  B.toRangeFrobenius.mul_assoc_cut

/-- The left unit law of a range passage with the cut on the passive leg (`RangeFrobenius.unit_mul_cut`). -/
theorem unit_mul_cut : (λ_ H).inv ≫ (B.unit ⊗ₘ B.e) ≫ B.mul = B.e :=
  B.toRangeFrobenius.unit_mul_cut

/-- The right unit law of a range passage with the cut on the passive leg (`RangeFrobenius.mul_unit_cut`). -/
theorem mul_unit_cut : (ρ_ H).inv ≫ (B.e ⊗ₘ B.unit) ≫ B.mul = B.e :=
  B.toRangeFrobenius.mul_unit_cut

/-- The Frobenius law of a range passage with the cut on the passive legs (`RangeFrobenius.frobenius_cut`). -/
theorem frobenius_cut :
    (B.e ⊗ₘ D.adjoint B.mul) ≫ (α_ H H H).inv ≫ (B.mul ⊗ₘ B.e) = B.mul ≫ D.adjoint B.mul :=
  B.toRangeFrobenius.frobenius_cut

section Unscaled

variable {B} {mu : H ⊗ H ⟶ H} {u : 𝟙_ C ⟶ H} {a b : ℂ} (hmul : B.mul = a • mu) (hunit : B.unit = b • u)
  (hab : a * b = 1)

include hmul hab in
/-- Before scaling, the product of a range passage reads its inputs on the range (`RangeFrobenius.tensor_mul₀`). -/
theorem tensor_mul₀ : (B.e ⊗ₘ B.e) ≫ mu = mu :=
  RangeFrobenius.tensor_mul₀ hmul hab

include hmul hab in
/-- Before scaling, the product of a range passage lands in the range (`RangeFrobenius.mul₀_proj`). -/
theorem mul₀_proj : mu ≫ B.e = mu :=
  RangeFrobenius.mul₀_proj hmul hab

include hunit hab in
/-- Before scaling, the unit of a range passage lands in the range (`RangeFrobenius.unit₀_proj`). -/
theorem unit₀_proj : u ≫ B.e = u :=
  RangeFrobenius.unit₀_proj hunit hab

include hmul hab in
/-- The associativity of a range passage before scaling (`RangeFrobenius.mul₀_assoc_cut`). -/
theorem mul₀_assoc_cut : (mu ⊗ₘ B.e) ≫ mu = (α_ H H H).hom ≫ (B.e ⊗ₘ mu) ≫ mu :=
  RangeFrobenius.mul₀_assoc_cut hmul hab

include hmul hunit hab in
/-- The left unit law of a range passage before scaling (`RangeFrobenius.unit₀_mul_cut`). -/
theorem unit₀_mul_cut : (λ_ H).inv ≫ (u ⊗ₘ B.e) ≫ mu = B.e :=
  RangeFrobenius.unit₀_mul_cut hmul hunit hab

include hmul hunit hab in
/-- The right unit law of a range passage before scaling (`RangeFrobenius.mul₀_unit_cut`). -/
theorem mul₀_unit_cut : (ρ_ H).inv ≫ (B.e ⊗ₘ u) ≫ mu = B.e :=
  RangeFrobenius.mul₀_unit_cut hmul hunit hab

include hmul hab in
/-- The special law of a range passage before scaling (`RangeFrobenius.mul₀_special`). -/
theorem mul₀_special : D.adjoint mu ≫ mu = ((starRingEnd ℂ) a * a)⁻¹ • B.e :=
  RangeFrobenius.mul₀_special hmul hab

include hmul hab in
/-- The Frobenius law of a range passage before scaling (`RangeFrobenius.mul₀_frobenius_cut`). -/
theorem mul₀_frobenius_cut :
    (B.e ⊗ₘ D.adjoint mu) ≫ (α_ H H H).inv ≫ (mu ⊗ₘ B.e) = mu ≫ D.adjoint mu :=
  RangeFrobenius.mul₀_frobenius_cut hmul hab

end Unscaled

end RangePassage

end SymPlGH.Evaluation.Odd.Structure
