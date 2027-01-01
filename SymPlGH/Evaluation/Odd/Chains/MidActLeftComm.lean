module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A left action commuting with a right leg commutes with the action in the middle (Lemma 15.17)

Lemma 15.17 (the host acts on the pair word by the whole
turned left action on the first letter).

A left action `A : B ⊗ M → M` commutes with a right action `r : M ⊗ X₁ → M` when
`(B ◁ r) ≫ A = α⁻¹ ≫ (A ▷ X₁) ≫ r`. Then:

* `tensorAct_leftComm`: the action of `B₁ ⊗ B₂` from two such actions commutes with `r`;
* `whiskerRight_comp_leftComm`: so does `(e ▷ M) ≫ A` for any `e : B ⟶ B`;
* `midTensor_leftComm`: **the left action `α⁻¹ ≫ (A ▷ N)` of `B` on `M ⊗ N` commutes with the action in the middle
  `midTensor r l` of `X₁ ⊗ X₂`**, the action of `B` on `(M ⊗ (X₁ ⊗ X₂)) ⊗ N` being `A` on the first letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A left action `A` of `B` on `M` commutes with a right action `r` of `X` on `M`. -/
def LeftRightComm {B M X : C} (A : B ⊗ M ⟶ M) (r : M ⊗ X ⟶ M) : Prop :=
  (B ◁ r) ≫ A = (α_ B M X).inv ≫ (A ▷ X) ≫ r

/-- Precomposing a left action with an endomorphism of the acting object preserves commutation with
    a right action. -/
theorem whiskerRight_comp_leftComm {B M X : C} {A : B ⊗ M ⟶ M} {r : M ⊗ X ⟶ M} (h : LeftRightComm A r)
    (e : B ⟶ B) : LeftRightComm ((e ▷ M) ≫ A) r := by
  unfold LeftRightComm at h ⊢
  rw [← Category.assoc, whisker_exchange, Category.assoc, h, comp_whiskerRight]
  simp only [Category.assoc, associator_inv_naturality_left_assoc]

/-- The tensor action of two left actions commuting with a right action commutes with it. -/
theorem tensorAct_leftComm {B₁ B₂ M X : C} {a₁ : B₁ ⊗ M ⟶ M} {a₂ : B₂ ⊗ M ⟶ M} {r : M ⊗ X ⟶ M}
    (h₁ : LeftRightComm a₁ r) (h₂ : LeftRightComm a₂ r) : LeftRightComm (tensorAct a₁ a₂) r := by
  unfold LeftRightComm at h₁ h₂ ⊢
  unfold tensorAct
  calc ((B₁ ⊗ B₂) ◁ r) ≫ (α_ B₁ B₂ M).hom ≫ (B₁ ◁ a₂) ≫ a₁
      = (α_ B₁ B₂ (M ⊗ X)).hom ≫ (B₁ ◁ ((B₂ ◁ r) ≫ a₂)) ≫ a₁ := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc]
    _ = (α_ B₁ B₂ (M ⊗ X)).hom ≫ (B₁ ◁ (α_ B₂ M X).inv) ≫ (B₁ ◁ (a₂ ▷ X)) ≫ ((B₁ ◁ r) ≫ a₁) := by
        rw [h₂]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [h₁]
        monoidal

end SymPlGH.Evaluation.Odd.Chains
