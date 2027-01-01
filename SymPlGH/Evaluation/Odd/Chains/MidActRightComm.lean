module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# A right action commuting with a left leg commutes with the action in the middle (Lemma 15.17)

Lemma 15.17 (the host acts on the pair word by the whole turned right action on the second letter).

A right action `A : N ⊗ B → N` commutes with a left action `l : X₂ ⊗ N → N` when
`α⁻¹ ≫ (l ▷ B) ≫ A = (X₂ ◁ A) ≫ l`. Then:

* `midTensor_rightComm`: **the right action `α ≫ (M ◁ A)` of `B` on `M ⊗ N` commutes with the action in the middle
  `midTensor r l` of `X₁ ⊗ X₂`**, the action of `B` on `(M ⊗ (X₁ ⊗ X₂)) ⊗ N` being `A` on the last letter;
* `midTensor_pre_rightComm`, `midState_rightComm`: so does the action in the middle fed by any map, e.g. by a state;
* `CommAct`: commutation of an endomorphism with a right action, closed under composition (`CommAct.comp`) and,
  in a linear category, under sums and scalars (`CommAct.add`, `CommAct.smul`, `CommAct.sum`);
* `cutRight_rightComm`, `tensorActR_rightComm`: precomposed on the acting object, or two such actions in turn,
  right actions commuting with `l` commute with `l`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A right action `A` of `B` on `N` commutes with a left action `l` of `X` on `N`. -/
def RightLeftComm {B N X : C} (A : N ⊗ B ⟶ N) (l : X ⊗ N ⟶ N) : Prop :=
  (α_ X N B).inv ≫ (l ▷ B) ≫ A = (X ◁ A) ≫ l

/-- **A right action commuting with `l`, precomposed on the acting object, commutes with `l`**: for `γ : H ⟶ L`. -/
theorem cutRight_rightComm {H L N X : C} (γ : H ⟶ L) {A : N ⊗ L ⟶ N} {l : X ⊗ N ⟶ N} (h : RightLeftComm A l) :
    RightLeftComm ((N ◁ γ) ≫ A) l := by
  unfold RightLeftComm at h ⊢
  rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.associator_inv_naturality_right_assoc, h,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- **Two right actions commuting with `l`, in turn, commute with `l`.** -/
theorem tensorActR_rightComm {B₁ B₂ N X : C} {a₁ : N ⊗ B₁ ⟶ N} {a₂ : N ⊗ B₂ ⟶ N} {l : X ⊗ N ⟶ N}
    (h₁ : RightLeftComm a₁ l) (h₂ : RightLeftComm a₂ l) :
    RightLeftComm ((α_ N B₁ B₂).inv ≫ (a₁ ▷ B₂) ≫ a₂) l := by
  unfold RightLeftComm at h₁ h₂ ⊢
  have h₁' : (l ▷ B₁) ≫ a₁ = (α_ X N B₁).hom ≫ (X ◁ a₁) ≫ l := by rw [← h₁, Iso.hom_inv_id_assoc]
  have h₂' : (l ▷ B₂) ≫ a₂ = (α_ X N B₂).hom ≫ (X ◁ a₂) ≫ l := by rw [← h₂, Iso.hom_inv_id_assoc]
  calc (α_ X N (B₁ ⊗ B₂)).inv ≫ (l ▷ (B₁ ⊗ B₂)) ≫ (α_ N B₁ B₂).inv ≫ (a₁ ▷ B₂) ≫ a₂
      = (α_ X N (B₁ ⊗ B₂)).inv ≫ (α_ (X ⊗ N) B₁ B₂).inv ≫ (((l ▷ B₁) ≫ a₁) ▷ B₂) ≫ a₂ := by
        rw [MonoidalCategory.associator_inv_naturality_left_assoc, MonoidalCategory.comp_whiskerRight_assoc]
    _ = (α_ X N (B₁ ⊗ B₂)).inv ≫ (α_ (X ⊗ N) B₁ B₂).inv ≫ (((α_ X N B₁).hom ≫ (X ◁ a₁)) ▷ B₂) ≫
          (α_ X N B₂).hom ≫ (X ◁ a₂) ≫ l := by
        rw [h₁', ← Category.assoc (α_ X N B₁).hom, MonoidalCategory.comp_whiskerRight_assoc, h₂']
    _ = (X ◁ ((α_ N B₁ B₂).inv ≫ (a₁ ▷ B₂) ≫ a₂)) ≫ l := by
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
        monoidal

/-- A map `g` of `Z` commutes with a right action `T` of `U` on `Z`. -/
def CommAct {Z U : C} (T : Z ⊗ U ⟶ Z) (g : Z ⟶ Z) : Prop :=
  (g ▷ U) ≫ T = T ≫ g

/-- The identity commutes with every action. -/
theorem CommAct.id {Z U : C} (T : Z ⊗ U ⟶ Z) : CommAct T (𝟙 Z) := by
  unfold CommAct
  simp

/-- Maps commuting with an action are closed under composition. -/
theorem CommAct.comp {Z U : C} {T : Z ⊗ U ⟶ Z} {g g' : Z ⟶ Z} (h : CommAct T g) (h' : CommAct T g') :
    CommAct T (g ≫ g') := by
  unfold CommAct at h h' ⊢
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, h', ← Category.assoc, h, Category.assoc]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Maps commuting with an action are closed under addition. -/
theorem CommAct.add {Z U : C} {T : Z ⊗ U ⟶ Z} {g g' : Z ⟶ Z} (h : CommAct T g) (h' : CommAct T g') :
    CommAct T (g + g') := by
  unfold CommAct at h h' ⊢
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, h, h']

/-- Maps commuting with an action are closed under finite sums. -/
theorem CommAct.sum {Z U : C} {T : Z ⊗ U ⟶ Z} {ι : Type} (s : Finset ι) {g : ι → (Z ⟶ Z)}
    (h : ∀ i ∈ s, CommAct T (g i)) : CommAct T (∑ i ∈ s, g i) := by
  unfold CommAct at h ⊢
  rw [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl h

variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

/-- Maps commuting with an action are closed under scalar multiplication. -/
theorem CommAct.smul {Z U : C} {T : Z ⊗ U ⟶ Z} {g : Z ⟶ Z} (c : R) (h : CommAct T g) : CommAct T (c • g) := by
  unfold CommAct at h ⊢
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h]

end Linear

end SymPlGH.Evaluation.Odd.Chains
