module

public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Structure.Opened
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The end cut as one map through a passage (Lemma 15.17)

See Lemma 15.17.

* `stateLMul_stateRMul_eq_pass`: for a state `t` passing a passage `P` literally, the left multiplication by `s`
  followed by the right multiplication by `t` is the pair state `s ⊗ t` placed before the letter, its second leg moved
  past the letter by `P`, and the two products.
* `pinch_eq_pass`: **the pinching `Σ_i (k L_(p_i)) (k R_(p_i))` is one map**: the pair state `Σ_i k p_i ⊗ k p_i`
  placed before the letter, moved by `P` and multiplied in; `pinch_actual`: hence it is actual when the pair state, the
  passage and the product are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The product of a left and a right multiplication through a passage**: `L_s R_t` is `s ⊗ t` before the letter, the
second leg moved past it by `P`, then the two products, when `t` passes `P` literally. -/
theorem stateLMul_stateRMul_eq_pass {A : C} (mul : A ⊗ A ⟶ A) (P : A ⊗ A ⟶ A ⊗ A) (s t : 𝟙_ C ⟶ A)
    (ht : (t ▷ A) ≫ P = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ t)) :
    stateLMul mul s ≫ stateRMul mul t = (λ_ A).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ▷ A) ≫ (α_ A A A).hom ≫
      (A ◁ P) ≫ (α_ A A A).inv ≫ (mul ▷ A) ≫ mul := by
  have e : (((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ P) =
      (((λ_ (𝟙_ C)).inv ≫ (s ▷ 𝟙_ C)) ▷ A) ≫ (α_ A (𝟙_ C) A).hom ≫ (A ◁ ((t ▷ A) ≫ P)) := by
    rw [MonoidalCategory.tensorHom_def]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp]
  have hs : (λ_ A).inv ≫ (s ▷ A) ≫ (ρ_ (A ⊗ A)).inv = (λ_ A).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (s ▷ 𝟙_ C)) ▷ A) ≫
      (α_ A (𝟙_ C) A).hom ≫ (A ◁ (λ_ A).hom) ≫ (A ◁ (ρ_ A).inv) ≫ (α_ A A (𝟙_ C)).inv := by
    monoidal
  have ex : ((A ⊗ A) ◁ t) ≫ (mul ▷ A) = (mul ▷ 𝟙_ C) ≫ (A ◁ t) := whisker_exchange mul t
  rw [reassoc_of% e, ht]
  unfold stateLMul stateRMul
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, reassoc_of% ex, rightUnitor_inv_naturality_assoc]
  simp only [← Category.assoc] at hs ⊢
  rw [hs]

section Linear

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The pinching by states passing a passage literally is one map** (Lemma 15.17): `Σ_i (k L_(p_i)) (k R_(p_i))` is
the pair state `Σ_i k p_i ⊗ k p_i` placed before the letter, its second leg moved past the letter by `P`, then the two
products. -/
theorem pinch_eq_pass {ι : Type*} [Fintype ι] {A : C} (mul : A ⊗ A ⟶ A) (P : A ⊗ A ⟶ A ⊗ A) (k : ℂ)
    (p : ι → (𝟙_ C ⟶ A)) (hp : ∀ i, (p i ▷ A) ≫ P = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ p i)) :
    ∑ i, (k • stateLMul mul (p i)) ≫ (k • stateRMul mul (p i)) =
      (λ_ A).inv ≫ ((∑ i, (λ_ (𝟙_ C)).inv ≫ ((k • p i) ⊗ₘ (k • p i))) ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ P) ≫
        (α_ A A A).inv ≫ (mul ▷ A) ≫ mul := by
  rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : ((k • p i) ▷ A) ≫ P = (λ_ A).hom ≫ (ρ_ A).inv ≫ (A ◁ (k • p i)) := by
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, hp i]
  have hL : stateLMul mul (k • p i) = k • stateLMul mul (p i) := by
    unfold stateLMul
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  have hR : stateRMul mul (k • p i) = k • stateRMul mul (p i) := by
    unfold stateRMul
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  rw [← hL, ← hR]
  exact stateLMul_stateRMul_eq_pass mul P (k • p i) (k • p i) ht

end Linear

section Actual

variable [Preadditive C] [Linear ℂ C] {d : MonoidalDagger C} (act : ActualClass d)

/-- **The map of a pair state through a passage is actual** when the pair state, the passage and the product are. -/
theorem pass_pinch_actual {A : C} {mul : A ⊗ A ⟶ A} {P : A ⊗ A ⟶ A ⊗ A} {c : 𝟙_ C ⟶ A ⊗ A}
    (hc : c ∈ act.actual) (hP : P ∈ act.actual) (hm : mul ∈ act.actual) :
    (λ_ A).inv ≫ (c ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ P) ≫ (α_ A A A).inv ≫ (mul ▷ A) ≫ mul ∈ act.actual := by
  have hl : (λ_ A).inv ∈ act.actual := by
    rw [← d.adjoint_leftUnitor]
    exact act.adjoint_mem (act.leftUnitor_mem A)
  have ha : (α_ A A A).inv ∈ act.actual := by
    rw [← d.adjoint_associator]
    exact act.adjoint_mem (act.associator_mem A A A)
  exact act.comp_mem hl (act.comp_mem (act.whiskerRight_mem A hc)
    (act.comp_mem (act.associator_mem A A A) (act.comp_mem (act.whiskerLeft_mem A hP)
      (act.comp_mem ha (act.comp_mem (act.whiskerRight_mem A hm) hm)))))

end Actual

end SymPlGH.Evaluation.Odd.Structure
