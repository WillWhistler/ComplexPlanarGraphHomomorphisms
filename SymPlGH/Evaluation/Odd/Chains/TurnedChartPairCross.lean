module

public import SymPlGH.Evaluation.Odd.Chains.TurnedChartPair

/-!
# The turned actions of two blocks through charts, with the inverse crossing read through the charts
(Section 15 and Lemma 15.17)

Section 15 and Lemma 15.17 (the lifted
opposite has product `m ∘ c⁻¹`).

The exchange of two turned actions only uses the crossing `c` back from `X₁ ⊗ X₂` to `X₂ ⊗ X₁` after the passages,
where the actions of the two blocks follow. So `κ ≫ c = 𝟙` may be weakened to: `κ ≫ c` is absorbed by the actions in
the order `X₂`, `X₁`. When the blocks are realized maps, their identities are projections and `κ ≫ c` is one of them,
so only the weakened form holds. Through charts it follows from the reversed-order law of `c`,
`c ≫ (F₂ ⊗ F₁) ≫ μ = (F₁ ⊗ F₂) ≫ μ`, together with that of `κ`:

* `turnLeft_exchange_of_absorb`, `turnRight_exchange_of_absorb`: **the exchanges of two turned actions** when `κ ≫ c`
  (resp. `σ ≫ c`) is absorbed by the actions;
* `turnLeftPair_mul_of_charts_cross`, `turnRightPair_mul_of_charts_cross`: **the turned actions of two blocks through
  multiplicative charts are modules for the crossed product** when the charts carry both crossings followed by the
  product to the reversed products.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P M X₁ X₂ : C}

section Left

variable {ρ₁ : P ⊗ X₁ ⟶ P} {ρ₂ : P ⊗ X₂ ⟶ P}

/-- **The exchange of two turned actions on one letter through the twist, with the crossing back absorbed by the
actions** (Section 15 and Lemma 15.17). -/
theorem turnLeft_exchange_of_absorb (r₁ : X₁ ⊗ P ⟶ P ⊗ X₁) (r₂ : X₂ ⊗ P ⟶ P ⊗ X₂)
    (κ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) (c : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁)
    (h21 : (X₂ ◁ ρ₁) ≫ r₂ = (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (P ◁ κ) ≫
      (α_ P X₁ X₂).inv ≫ (ρ₁ ▷ X₂))
    (h12 : (X₁ ◁ ρ₂) ≫ r₁ = (α_ X₁ P X₂).inv ≫ (r₁ ▷ X₂) ≫ (α_ P X₁ X₂).hom ≫ (P ◁ c) ≫
      (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁))
    (hκP : (α_ X₂ X₁ P).inv ≫ (κ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ r₂) ≫ (α_ X₁ P X₂).inv ≫ (r₁ ▷ X₂) ≫
      (α_ P X₁ X₂).hom = (X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (P ◁ κ))
    (hκc : (P ◁ (κ ≫ c)) ≫ (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁ = (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁)
    (hρ : (P ◁ κ) ≫ (α_ P X₁ X₂).inv ≫ (ρ₁ ▷ X₂) ≫ ρ₂ = (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁) :
    (X₂ ◁ turnLeftAct r₁ ρ₁) ≫ turnLeftAct r₂ ρ₂ =
      (α_ X₂ X₁ P).inv ≫ (κ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ turnLeftAct r₂ ρ₂) ≫ turnLeftAct r₁ ρ₁ := by
  unfold turnLeftAct
  have hL : (X₂ ◁ (r₁ ≫ ρ₁)) ≫ r₂ ≫ ρ₂ =
      (X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁ := by
    calc (X₂ ◁ (r₁ ≫ ρ₁)) ≫ r₂ ≫ ρ₂ = (X₂ ◁ r₁) ≫ ((X₂ ◁ ρ₁) ≫ r₂) ≫ ρ₂ := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫
            ((P ◁ κ) ≫ (α_ P X₁ X₂).inv ≫ (ρ₁ ▷ X₂) ≫ ρ₂) := by
          rw [h21]
          simp only [Category.assoc]
      _ = _ := by rw [hρ]
  have hR : (X₁ ◁ (r₂ ≫ ρ₂)) ≫ r₁ ≫ ρ₁ =
      (X₁ ◁ r₂) ≫ (α_ X₁ P X₂).inv ≫ (r₁ ▷ X₂) ≫ (α_ P X₁ X₂).hom ≫ (P ◁ c) ≫ (α_ P X₂ X₁).inv ≫
        (ρ₂ ▷ X₁) ≫ ρ₁ := by
    calc (X₁ ◁ (r₂ ≫ ρ₂)) ≫ r₁ ≫ ρ₁ = (X₁ ◁ r₂) ≫ ((X₁ ◁ ρ₂) ≫ r₁) ≫ ρ₁ := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by
          rw [h12]
          simp only [Category.assoc]
  rw [hL, hR]
  calc (X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁
      = (X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫
          ((P ◁ (κ ≫ c)) ≫ (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁) := by
        rw [hκc]
    _ = ((X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (P ◁ κ)) ≫ (P ◁ c) ≫
          (α_ P X₂ X₁).inv ≫ (ρ₂ ▷ X₁) ≫ ρ₁ := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [← hκP]
        simp only [Category.assoc]

end Left

section Right

variable {la₁ : X₁ ⊗ P ⟶ P} {la₂ : X₂ ⊗ P ⟶ P}

/-- **The exchange of two turned right actions on one letter through `σ`, with the crossing back absorbed by the
actions** (Section 15 and Lemma 15.17). -/
theorem turnRight_exchange_of_absorb (p₁ : P ⊗ X₁ ⟶ X₁ ⊗ P) (p₂ : P ⊗ X₂ ⟶ X₂ ⊗ P) (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂)
    (c : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁)
    (h21 : (la₂ ▷ X₁) ≫ p₁ = (α_ X₂ P X₁).hom ≫ (X₂ ◁ p₁) ≫ (α_ X₂ X₁ P).inv ≫ (σ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫
      (X₁ ◁ la₂))
    (h12 : (la₁ ▷ X₂) ≫ p₂ = (α_ X₁ P X₂).hom ≫ (X₁ ◁ p₂) ≫ (α_ X₁ X₂ P).inv ≫ (c ▷ P) ≫ (α_ X₂ X₁ P).hom ≫
      (X₂ ◁ la₁))
    (hσP : (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (p₁ ▷ X₂) ≫ (α_ X₁ P X₂).hom ≫ (X₁ ◁ p₂) ≫ (α_ X₁ X₂ P).inv =
      (α_ P X₂ X₁).inv ≫ (p₂ ▷ X₁) ≫ (α_ X₂ P X₁).hom ≫ (X₂ ◁ p₁) ≫ (α_ X₂ X₁ P).inv ≫ (σ ▷ P))
    (hσc : ((σ ≫ c) ▷ P) ≫ (α_ X₂ X₁ P).hom ≫ (X₂ ◁ la₁) ≫ la₂ = (α_ X₂ X₁ P).hom ≫ (X₂ ◁ la₁) ≫ la₂)
    (hla : (σ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ la₂) ≫ la₁ = (α_ X₂ X₁ P).hom ≫ (X₂ ◁ la₁) ≫ la₂) :
    (α_ P X₂ X₁).inv ≫ (turnRightAct p₂ la₂ ▷ X₁) ≫ turnRightAct p₁ la₁ =
      (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (turnRightAct p₁ la₁ ▷ X₂) ≫ turnRightAct p₂ la₂ := by
  unfold turnRightAct
  have hL : (α_ P X₂ X₁).inv ≫ ((p₂ ≫ la₂) ▷ X₁) ≫ p₁ ≫ la₁ =
      (α_ P X₂ X₁).inv ≫ (p₂ ▷ X₁) ≫ (α_ X₂ P X₁).hom ≫ (X₂ ◁ p₁) ≫ (α_ X₂ X₁ P).inv ≫ (α_ X₂ X₁ P).hom ≫
        (X₂ ◁ la₁) ≫ la₂ := by
    calc (α_ P X₂ X₁).inv ≫ ((p₂ ≫ la₂) ▷ X₁) ≫ p₁ ≫ la₁
        = (α_ P X₂ X₁).inv ≫ (p₂ ▷ X₁) ≫ ((la₂ ▷ X₁) ≫ p₁) ≫ la₁ := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = (α_ P X₂ X₁).inv ≫ (p₂ ▷ X₁) ≫ (α_ X₂ P X₁).hom ≫ (X₂ ◁ p₁) ≫ (α_ X₂ X₁ P).inv ≫
            ((σ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ la₂) ≫ la₁) := by
          rw [h21]
          simp only [Category.assoc]
      _ = _ := by rw [hla]
  have hR : (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ ((p₁ ≫ la₁) ▷ X₂) ≫ p₂ ≫ la₂ =
      ((P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (p₁ ▷ X₂) ≫ (α_ X₁ P X₂).hom ≫ (X₁ ◁ p₂) ≫ (α_ X₁ X₂ P).inv) ≫
        (c ▷ P) ≫ (α_ X₂ X₁ P).hom ≫ (X₂ ◁ la₁) ≫ la₂ := by
    calc (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ ((p₁ ≫ la₁) ▷ X₂) ≫ p₂ ≫ la₂
        = (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (p₁ ▷ X₂) ≫ ((la₁ ▷ X₂) ≫ p₂) ≫ la₂ := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = _ := by
          rw [h12]
          simp only [Category.assoc]
  rw [hL, hR, hσP]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hσc]

end Right

/-- **The turned actions of two blocks through multiplicative charts are a module for the crossed product**
(Section 15 and Lemma 15.17), when the charts carry `κ` and the crossing back `c`, each followed by the product,
to the reversed products. -/
theorem turnLeftPair_mul_of_charts_cross {a : P ⊗ M ⟶ P} {μ : M ⊗ M ⟶ M}
    (ha : (a ▷ M) ≫ a = (α_ P M M).hom ≫ (P ◁ μ) ≫ a) {F₁ : X₁ ⟶ M} {F₂ : X₂ ⟶ M}
    {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂} (hF₁ : m₁ ≫ F₁ = (F₁ ⊗ₘ F₁) ≫ μ)
    (hF₂ : m₂ ≫ F₂ = (F₂ ⊗ₘ F₂) ≫ μ) {r₁ : X₁ ⊗ P ⟶ P ⊗ X₁} {r₂ : X₂ ⊗ P ⟶ P ⊗ X₂}
    {τ₁ : X₁ ⊗ X₁ ⟶ X₁ ⊗ X₁} {τ₂ : X₂ ⊗ X₂ ⟶ X₂ ⊗ X₂}
    (hn₁ : (X₁ ◁ algRightAct a F₁) ≫ r₁ = (α_ X₁ P X₁).inv ≫ (r₁ ▷ X₁) ≫ (α_ P X₁ X₁).hom ≫ (P ◁ τ₁) ≫
      (α_ P X₁ X₁).inv ≫ (algRightAct a F₁ ▷ X₁))
    (hp₁ : ((τ₁ ≫ m₁) ▷ P) ≫ r₁ = (α_ X₁ X₁ P).hom ≫ (X₁ ◁ r₁) ≫ (α_ X₁ P X₁).inv ≫ (r₁ ▷ X₁) ≫
      (α_ P X₁ X₁).hom ≫ (P ◁ (τ₁ ≫ m₁)))
    (hn₂ : (X₂ ◁ algRightAct a F₂) ≫ r₂ = (α_ X₂ P X₂).inv ≫ (r₂ ▷ X₂) ≫ (α_ P X₂ X₂).hom ≫ (P ◁ τ₂) ≫
      (α_ P X₂ X₂).inv ≫ (algRightAct a F₂ ▷ X₂))
    (hp₂ : ((τ₂ ≫ m₂) ▷ P) ≫ r₂ = (α_ X₂ X₂ P).hom ≫ (X₂ ◁ r₂) ≫ (α_ X₂ P X₂).inv ≫ (r₂ ▷ X₂) ≫
      (α_ P X₂ X₂).hom ≫ (P ◁ (τ₂ ≫ m₂)))
    {κ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂} {c : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁}
    (h21 : (X₂ ◁ algRightAct a F₁) ≫ r₂ = (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (P ◁ κ) ≫
      (α_ P X₁ X₂).inv ≫ (algRightAct a F₁ ▷ X₂))
    (h12 : (X₁ ◁ algRightAct a F₂) ≫ r₁ = (α_ X₁ P X₂).inv ≫ (r₁ ▷ X₂) ≫ (α_ P X₁ X₂).hom ≫ (P ◁ c) ≫
      (α_ P X₂ X₁).inv ≫ (algRightAct a F₂ ▷ X₁))
    (hκP : (α_ X₂ X₁ P).inv ≫ (κ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ r₂) ≫ (α_ X₁ P X₂).inv ≫ (r₁ ▷ X₂) ≫
      (α_ P X₁ X₂).hom = (X₂ ◁ r₁) ≫ (α_ X₂ P X₁).inv ≫ (r₂ ▷ X₁) ≫ (α_ P X₂ X₁).hom ≫ (P ◁ κ))
    (hμ : κ ≫ (F₁ ⊗ₘ F₂) ≫ μ = (F₂ ⊗ₘ F₁) ≫ μ) (hcμ : c ≫ (F₂ ⊗ₘ F₁) ≫ μ = (F₁ ⊗ₘ F₂) ≫ μ) :
    (crossedMul κ (τ₁ ≫ m₁) (τ₂ ≫ m₂) ▷ P) ≫
        tensorAct (turnLeftAct r₁ (algRightAct a F₁)) (turnLeftAct r₂ (algRightAct a F₂)) =
      (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) P).hom ≫
        ((X₁ ⊗ X₂) ◁ tensorAct (turnLeftAct r₁ (algRightAct a F₁)) (turnLeftAct r₂ (algRightAct a F₂))) ≫
        tensorAct (turnLeftAct r₁ (algRightAct a F₁)) (turnLeftAct r₂ (algRightAct a F₂)) := by
  have hρ := algRightAct_twist ha F₁ F₂ κ hμ
  have hρc := algRightAct_twist ha F₂ F₁ c hcμ
  have hκc : (P ◁ (κ ≫ c)) ≫ (α_ P X₂ X₁).inv ≫ (algRightAct a F₂ ▷ X₁) ≫ algRightAct a F₁ =
      (α_ P X₂ X₁).inv ≫ (algRightAct a F₂ ▷ X₁) ≫ algRightAct a F₁ := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hρc, hρ]
  exact tensorAct_mul κ (turnLeftAct_mul (algRightAct_mul_of_chart ha hF₁) hn₁ hp₁)
    (turnLeftAct_mul (algRightAct_mul_of_chart ha hF₂) hn₂ hp₂)
    (turnLeft_exchange_of_absorb r₁ r₂ κ c h21 h12 hκP hκc hρ)

/-- **The turned right actions of two blocks through multiplicative charts are a right module for the crossed
product** (Section 15 and Lemma 15.17), when the charts carry `σ` and the crossing
back `c`, each followed by the product, to the reversed products. -/
theorem turnRightPair_mul_of_charts_cross {l : M ⊗ P ⟶ P} {μ : M ⊗ M ⟶ M}
    (hl : (μ ▷ P) ≫ l = (α_ M M P).hom ≫ (M ◁ l) ≫ l) {F₁ : X₁ ⟶ M} {F₂ : X₂ ⟶ M}
    {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂} (hF₁ : m₁ ≫ F₁ = (F₁ ⊗ₘ F₁) ≫ μ)
    (hF₂ : m₂ ≫ F₂ = (F₂ ⊗ₘ F₂) ≫ μ) {p₁ : P ⊗ X₁ ⟶ X₁ ⊗ P} {p₂ : P ⊗ X₂ ⟶ X₂ ⊗ P}
    {τ₁ : X₁ ⊗ X₁ ⟶ X₁ ⊗ X₁} {τ₂ : X₂ ⊗ X₂ ⟶ X₂ ⊗ X₂}
    (hn₁ : (algLeftAct l F₁ ▷ X₁) ≫ p₁ = (α_ X₁ P X₁).hom ≫ (X₁ ◁ p₁) ≫ (α_ X₁ X₁ P).inv ≫ (τ₁ ▷ P) ≫
      (α_ X₁ X₁ P).hom ≫ (X₁ ◁ algLeftAct l F₁))
    (hp₁ : (P ◁ (τ₁ ≫ m₁)) ≫ p₁ = (α_ P X₁ X₁).inv ≫ (p₁ ▷ X₁) ≫ (α_ X₁ P X₁).hom ≫ (X₁ ◁ p₁) ≫
      (α_ X₁ X₁ P).inv ≫ ((τ₁ ≫ m₁) ▷ P))
    (hn₂ : (algLeftAct l F₂ ▷ X₂) ≫ p₂ = (α_ X₂ P X₂).hom ≫ (X₂ ◁ p₂) ≫ (α_ X₂ X₂ P).inv ≫ (τ₂ ▷ P) ≫
      (α_ X₂ X₂ P).hom ≫ (X₂ ◁ algLeftAct l F₂))
    (hp₂ : (P ◁ (τ₂ ≫ m₂)) ≫ p₂ = (α_ P X₂ X₂).inv ≫ (p₂ ▷ X₂) ≫ (α_ X₂ P X₂).hom ≫ (X₂ ◁ p₂) ≫
      (α_ X₂ X₂ P).inv ≫ ((τ₂ ≫ m₂) ▷ P))
    {σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂} {c : X₁ ⊗ X₂ ⟶ X₂ ⊗ X₁}
    (h21 : (algLeftAct l F₂ ▷ X₁) ≫ p₁ = (α_ X₂ P X₁).hom ≫ (X₂ ◁ p₁) ≫ (α_ X₂ X₁ P).inv ≫ (σ ▷ P) ≫
      (α_ X₁ X₂ P).hom ≫ (X₁ ◁ algLeftAct l F₂))
    (h12 : (algLeftAct l F₁ ▷ X₂) ≫ p₂ = (α_ X₁ P X₂).hom ≫ (X₁ ◁ p₂) ≫ (α_ X₁ X₂ P).inv ≫ (c ▷ P) ≫
      (α_ X₂ X₁ P).hom ≫ (X₂ ◁ algLeftAct l F₁))
    (hσP : (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (p₁ ▷ X₂) ≫ (α_ X₁ P X₂).hom ≫ (X₁ ◁ p₂) ≫ (α_ X₁ X₂ P).inv =
      (α_ P X₂ X₁).inv ≫ (p₂ ▷ X₁) ≫ (α_ X₂ P X₁).hom ≫ (X₂ ◁ p₁) ≫ (α_ X₂ X₁ P).inv ≫ (σ ▷ P))
    (hμ : σ ≫ (F₁ ⊗ₘ F₂) ≫ μ = (F₂ ⊗ₘ F₁) ≫ μ) (hcμ : c ≫ (F₂ ⊗ₘ F₁) ≫ μ = (F₁ ⊗ₘ F₂) ≫ μ) :
    (P ◁ crossedMul σ (τ₁ ≫ m₁) (τ₂ ≫ m₂)) ≫
        tensorActR (turnRightAct p₁ (algLeftAct l F₁)) (turnRightAct p₂ (algLeftAct l F₂)) =
      (α_ P (X₁ ⊗ X₂) (X₁ ⊗ X₂)).inv ≫
        (tensorActR (turnRightAct p₁ (algLeftAct l F₁)) (turnRightAct p₂ (algLeftAct l F₂)) ▷ (X₁ ⊗ X₂)) ≫
        tensorActR (turnRightAct p₁ (algLeftAct l F₁)) (turnRightAct p₂ (algLeftAct l F₂)) := by
  have hla := algLeftAct_twist hl F₁ F₂ σ hμ
  have hlc := algLeftAct_twist hl F₂ F₁ c hcμ
  have hσc : ((σ ≫ c) ▷ P) ≫ (α_ X₂ X₁ P).hom ≫ (X₂ ◁ algLeftAct l F₁) ≫ algLeftAct l F₂ =
      (α_ X₂ X₁ P).hom ≫ (X₂ ◁ algLeftAct l F₁) ≫ algLeftAct l F₂ := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hlc, hla]
  exact tensorActR_mul σ (turnRightAct_mul (algLeftAct_mul_of_chart hl hF₁) hn₁ hp₁)
    (turnRightAct_mul (algLeftAct_mul_of_chart hl hF₂) hn₂ hp₂)
    (turnRight_exchange_of_absorb p₁ p₂ σ c h21 h12 hσP hσc hla)

end SymPlGH.Evaluation.Odd.Chains
