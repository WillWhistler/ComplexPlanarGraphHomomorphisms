module

public import SymPlGH.Evaluation.Odd.Chains.MidActLeftComm

/-!
# A turned block action commutes with a right leg (Lemma 15.17)

Lemma 15.17 (a vacuum acts by its right action turned left by the passage).

A block `B` acting on `M` by its passage `p_M : B ⊗ M → M ⊗ B` followed by a right action `act : M ⊗ B → M` commutes
with a right leg `r : M ⊗ H → M` (`turned_leftRightComm`) when

* the passage is natural for `r`: `(B ◁ r) ≫ p_M = p_(M ⊗ H) ≫ (r ▷ B)`, and multiplicative,
  `p_(M ⊗ H) = α⁻¹ ≫ (p_M ▷ H) ≫ α ≫ (M ◁ p_H) ≫ α⁻¹`;
* the two right actions cross through the passage of `B` over `H`:
  `α ≫ (M ◁ p_H) ≫ α⁻¹ ≫ (r ▷ B) ≫ act = (act ▷ H) ≫ r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A block acting by its passage and a right action commutes with a right leg** when the passage is natural for the
leg and multiplicative, and the two right actions cross through the passage of the block over the leg's object. -/
theorem turned_leftRightComm {B M H : C} (pM : B ⊗ M ⟶ M ⊗ B) (pH : B ⊗ H ⟶ H ⊗ B)
    (pMH : B ⊗ (M ⊗ H) ⟶ (M ⊗ H) ⊗ B) (act : M ⊗ B ⟶ M) (r : M ⊗ H ⟶ M)
    (htensor : pMH = (α_ B M H).inv ≫ (pM ▷ H) ≫ (α_ M B H).hom ≫ (M ◁ pH) ≫ (α_ M H B).inv)
    (hnat : (B ◁ r) ≫ pM = pMH ≫ (r ▷ B))
    (hcross : (α_ M B H).hom ≫ (M ◁ pH) ≫ (α_ M H B).inv ≫ (r ▷ B) ≫ act = (act ▷ H) ≫ r) :
    LeftRightComm (pM ≫ act) r := by
  unfold LeftRightComm
  rw [← Category.assoc, hnat, htensor, comp_whiskerRight]
  simp only [Category.assoc, hcross]

end SymPlGH.Evaluation.Odd.Chains
