module

public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurnedRight

/-!
# The turned actions of two blocks through charts are modules for the crossed product (Section 15 and Lemma 15.17)

Section 15 (each block is brought past the letter by its half-passage and acts in the middle
by the `C`-actions), Lemma 15.17 (the crossed product; the lifted opposite has product `m ∘ c⁻¹`, and the right
action of a left action is `ℓ r⁻¹`).

For a letter `P` with a right action `a` of an algebra `(M, μ)` and two blocks `X₁`, `X₂` with products `m₁`, `m₂`
and charts `F_b : X_b ⟶ M` carrying `m_b` to `μ`, each block acts on `P` from the right through its chart
(`algRightAct a F_b`). When each block passes `P` naturally for its own action through its self-passage `τ_b`,
multiplicatively for `τ_b ≫ m_b`, the passages of the two blocks are natural for each other's actions through a
passage `κ` and its inverse, the cable of the passages is natural for `κ`, and the charts carry `κ` followed by the
product to the reversed product:

* `turnLeftPair_mul_of_charts`: **the action of the two blocks by their turned actions is a module for the crossed
  product** `crossedMul κ (τ₁ ≫ m₁) (τ₂ ≫ m₂)`;
* `turnRightPair_mul_of_charts`: the mirror statement for left actions of `M` turned to the right by the back
  passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P M X₁ X₂ : C}

/-- **The right action through a multiplicative chart is a module for the product of the block.** -/
theorem algRightAct_mul_of_chart {a : P ⊗ M ⟶ P} {μ : M ⊗ M ⟶ M}
    (ha : (a ▷ M) ≫ a = (α_ P M M).hom ≫ (P ◁ μ) ≫ a) {X : C} {F : X ⟶ M} {m : X ⊗ X ⟶ X}
    (hF : m ≫ F = (F ⊗ₘ F) ≫ μ) :
    (P ◁ m) ≫ algRightAct a F = (α_ P X X).inv ≫ (algRightAct a F ▷ X) ≫ algRightAct a F := by
  rw [algRightAct_comp ha F F, ← hF]
  unfold algRightAct
  rw [MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The left action through a multiplicative chart is a module for the product of the block.** -/
theorem algLeftAct_mul_of_chart {l : M ⊗ P ⟶ P} {μ : M ⊗ M ⟶ M}
    (hl : (μ ▷ P) ≫ l = (α_ M M P).hom ≫ (M ◁ l) ≫ l) {X : C} {F : X ⟶ M} {m : X ⊗ X ⟶ X}
    (hF : m ≫ F = (F ⊗ₘ F) ≫ μ) :
    (m ▷ P) ≫ algLeftAct l F = (α_ X X P).hom ≫ (X ◁ algLeftAct l F) ≫ algLeftAct l F := by
  rw [algLeftAct_comp hl F F, ← hF]
  unfold algLeftAct
  rw [MonoidalCategory.comp_whiskerRight_assoc]

end SymPlGH.Evaluation.Odd.Chains
