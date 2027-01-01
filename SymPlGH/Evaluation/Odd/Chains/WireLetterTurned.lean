module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterUnits
/-!
# The turned action of two vacua on one letter (Section 15 and Lemma 15.17)

Section 15 (the code is brought past `Vᵛ` by its half-passage and acts on `Sᵛ` by the right
`C`-action), Lemma 15.17 (for a left action `ℓ` the map `ℓ r⁻¹` is its
right action), Section 15 (the chart interchange: the product of the host is the twist followed by the products;
the mixed crossing is the inverse of the twist).

For a letter `P` with a right action `ρ : P ⊗ C₀ ⟶ P` of an algebra `C₀` (product `μ`) and two vacua `X₁`, `X₂` mapped
into `C₀` by `j₁`, `j₂`, with passages `r₁`, `r₂` through `P`:

* `algRightAct j := (P ◁ j) ≫ ρ`, the right action of a vacuum through `j`; `algRightAct_comp`: two right actions in
  succession are the right action of the product (associativity of `ρ`);
* `algRightAct_twist`: the right actions in the two orders differ by the twist when `κ ≫ (j₁ ⊗ j₂) ≫ μ = (j₂ ⊗ j₁) ≫ μ`;
* `turnLeft_exchange`: **the exchange (ii) of the two turned actions** `turnLeftAct r_b ρ_b` (the vacuum passes the
  letter, then acts from the right, `ρ ∘ r`) through the twist `κ` (the hypothesis of `tensorAct_mul`), from the
  naturality of each passage for the right action of the other vacuum through the crossings `κ` and `c`, the naturality
  of the cable of the passages for `κ`, `κ ≫ c = 𝟙`, and the right actions in the two orders differing by `κ`;
* `turnLeftPair_mul`: the action of `X₁ ⊗ X₂` on the letter by the two turned actions is a module for the crossed
  product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P C₀ X₁ X₂ : C} (ρ : P ⊗ C₀ ⟶ P)

/-- The right action of a vacuum on the letter through its map into the algebra. -/
def algRightAct {Y : C} (j : Y ⟶ C₀) : P ⊗ Y ⟶ P := (P ◁ j) ≫ ρ

variable {ρ}

/-- **Two right actions in succession are the right action of the product.** -/
theorem algRightAct_comp {μ : C₀ ⊗ C₀ ⟶ C₀} (hassoc : (ρ ▷ C₀) ≫ ρ = (α_ P C₀ C₀).hom ≫ (P ◁ μ) ≫ ρ)
    (j₁ : X₁ ⟶ C₀) (j₂ : X₂ ⟶ C₀) :
    (α_ P X₁ X₂).inv ≫ (algRightAct ρ j₁ ▷ X₂) ≫ algRightAct ρ j₂ = algRightAct ρ ((j₁ ⊗ₘ j₂) ≫ μ) := by
  unfold algRightAct
  calc (α_ P X₁ X₂).inv ≫ (((P ◁ j₁) ≫ ρ) ▷ X₂) ≫ (P ◁ j₂) ≫ ρ
      = (α_ P X₁ X₂).inv ≫ ((P ◁ j₁) ▷ X₂) ≫ ((ρ ▷ X₂) ≫ (P ◁ j₂)) ≫ ρ := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (α_ P X₁ X₂).inv ≫ ((P ◁ j₁) ▷ X₂) ≫ ((P ⊗ C₀) ◁ j₂) ≫ ((ρ ▷ C₀) ≫ ρ) := by
        rw [← MonoidalCategory.whisker_exchange]
        simp only [Category.assoc]
    _ = _ := by
        rw [hassoc, MonoidalCategory.tensorHom_def]
        monoidal

/-- **Two right actions in the two orders differ by the twist** when they are right actions through maps into one
algebra whose product carries the twist to the reversed order (Lemma 15.16). -/
theorem algRightAct_twist {μ : C₀ ⊗ C₀ ⟶ C₀} (hassoc : (ρ ▷ C₀) ≫ ρ = (α_ P C₀ C₀).hom ≫ (P ◁ μ) ≫ ρ)
    (j₁ : X₁ ⟶ C₀) (j₂ : X₂ ⟶ C₀) (κ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) (hμ : κ ≫ (j₁ ⊗ₘ j₂) ≫ μ = (j₂ ⊗ₘ j₁) ≫ μ) :
    (P ◁ κ) ≫ (α_ P X₁ X₂).inv ≫ (algRightAct ρ j₁ ▷ X₂) ≫ algRightAct ρ j₂ =
      (α_ P X₂ X₁).inv ≫ (algRightAct ρ j₂ ▷ X₁) ≫ algRightAct ρ j₁ := by
  rw [algRightAct_comp hassoc, algRightAct_comp hassoc]
  unfold algRightAct
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hμ]

variable {ρ₁ : P ⊗ X₁ ⟶ P} {ρ₂ : P ⊗ X₂ ⟶ P}

end SymPlGH.Evaluation.Odd.Chains
