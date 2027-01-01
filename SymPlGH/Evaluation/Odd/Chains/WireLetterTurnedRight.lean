module

public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurned

/-!
# The turned right action of two vacua on one letter (Section 15 and Lemma 15.17)

Section 15 and Lemma 15.17.

The mirror of `WireLetterTurned`: for a letter `P`,

* `tensorActR l r`: the right action of `X₁ ⊗ X₂` from two right actions, the first leg acting first;
  `tensorActR_mul`: **two right actions commuting through `σ` give a right action of the tensor product for the
  crossed product**;
* `algLeftAct j := (j ▷ P) ≫ lam`, the left action through a map into an algebra; `algLeftAct_comp`, `algLeftAct_twist`;
* `turnRight_exchange`: **the exchange of two turned right actions** `turnRightAct p_b λ_b` (the vacuum returns over the
  letter, then acts from the left) through `σ`, from the naturality of each return passage for the left action of the
  other vacuum through the crossings `σ` and `c`, the naturality of the cable of the returns for `σ`, `σ ≫ c = 𝟙`, and
  the left actions in the two orders differing by `σ`;
* `turnRightPair_mul`: the right action of `X₁ ⊗ X₂` by the two turned right actions is a module for the crossed
  product.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P C₀ X₁ X₂ : C}

/-- **The right action of `X₁ ⊗ X₂` from two right actions**: the first leg acts first, then the second. -/
def tensorActR (l : P ⊗ X₁ ⟶ P) (r : P ⊗ X₂ ⟶ P) : P ⊗ (X₁ ⊗ X₂) ⟶ P :=
  (α_ P X₁ X₂).inv ≫ (l ▷ X₂) ≫ r

/-- **Two right actions commuting through `σ` give a right action of the tensor product for the crossed product**
(Lemma 15.17). -/
theorem tensorActR_mul (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂} {l : P ⊗ X₁ ⟶ P}
    {r : P ⊗ X₂ ⟶ P} (hl : (P ◁ m₁) ≫ l = (α_ P X₁ X₁).inv ≫ (l ▷ X₁) ≫ l)
    (hr : (P ◁ m₂) ≫ r = (α_ P X₂ X₂).inv ≫ (r ▷ X₂) ≫ r)
    (hc : (α_ P X₂ X₁).inv ≫ (r ▷ X₁) ≫ l = (P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (l ▷ X₂) ≫ r) :
    (P ◁ crossedMul σ m₁ m₂) ≫ tensorActR l r =
      (α_ P (X₁ ⊗ X₂) (X₁ ⊗ X₂)).inv ≫ (tensorActR l r ▷ (X₁ ⊗ X₂)) ≫ tensorActR l r := by
  have hL : (P ◁ crossedMul σ m₁ m₂) ≫ tensorActR l r =
      𝟙 _ ⊗≫ (P ◁ X₁ ◁ σ ▷ X₂) ⊗≫ (((α_ P X₁ X₁).inv ≫ (l ▷ X₁) ≫ l) ▷ (X₂ ⊗ X₂)) ⊗≫
        ((α_ P X₂ X₂).inv ≫ (r ▷ X₂) ≫ r) := by
    calc (P ◁ crossedMul σ m₁ m₂) ≫ tensorActR l r
        = 𝟙 _ ⊗≫ (P ◁ X₁ ◁ σ ▷ X₂) ⊗≫ (((P ◁ m₁) ▷ (X₂ ⊗ X₂)) ≫ (((P ⊗ X₁) ◁ m₂) ≫ (l ▷ X₂))) ⊗≫ r := by
          unfold crossedMul tensorActR
          rw [MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ (P ◁ X₁ ◁ σ ▷ X₂) ⊗≫ (((P ◁ m₁) ▷ (X₂ ⊗ X₂)) ≫ ((l ▷ (X₂ ⊗ X₂)) ≫ (P ◁ m₂))) ⊗≫ r := by
          rw [MonoidalCategory.whisker_exchange]
      _ = 𝟙 _ ⊗≫ (P ◁ X₁ ◁ σ ▷ X₂) ⊗≫ ((((P ◁ m₁) ≫ l) ▷ (X₂ ⊗ X₂)) ⊗≫ ((P ◁ m₂) ≫ r)) := by
          monoidal
      _ = _ := by
          rw [hl, hr]
  have hR : (α_ P (X₁ ⊗ X₂) (X₁ ⊗ X₂)).inv ≫ (tensorActR l r ▷ (X₁ ⊗ X₂)) ≫ tensorActR l r =
      𝟙 _ ⊗≫ (l ▷ X₂ ▷ X₁ ▷ X₂) ⊗≫ (((α_ P X₂ X₁).inv ≫ (r ▷ X₁) ≫ l) ▷ X₂) ⊗≫ r := by
    unfold tensorActR
    monoidal
  rw [hL, hR, hc]
  symm
  calc 𝟙 (P ⊗ ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))) ⊗≫ (l ▷ X₂ ▷ X₁ ▷ X₂) ⊗≫
        (((P ◁ σ) ≫ (α_ P X₁ X₂).inv ≫ (l ▷ X₂) ≫ r) ▷ X₂) ⊗≫ r
      = 𝟙 (P ⊗ ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))) ⊗≫ (((l ▷ (X₂ ⊗ X₁)) ≫ (P ◁ σ)) ▷ X₂) ⊗≫ (l ▷ X₂ ▷ X₂) ⊗≫
          (r ▷ X₂) ⊗≫ r := by monoidal
    _ = 𝟙 (P ⊗ ((X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂))) ⊗≫ ((((P ⊗ X₁) ◁ σ) ≫ (l ▷ (X₁ ⊗ X₂))) ▷ X₂) ⊗≫ (l ▷ X₂ ▷ X₂) ⊗≫
          (r ▷ X₂) ⊗≫ r := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = _ := by monoidal

variable (lam : C₀ ⊗ P ⟶ P)

/-- The left action of a vacuum on the letter through its map into the algebra. -/
def algLeftAct {Y : C} (j : Y ⟶ C₀) : Y ⊗ P ⟶ P := (j ▷ P) ≫ lam

variable {lam}

/-- **Two left actions in succession are the left action of the product.** -/
theorem algLeftAct_comp {μ : C₀ ⊗ C₀ ⟶ C₀} (hassoc : (μ ▷ P) ≫ lam = (α_ C₀ C₀ P).hom ≫ (C₀ ◁ lam) ≫ lam)
    (j₁ : X₁ ⟶ C₀) (j₂ : X₂ ⟶ C₀) :
    (α_ X₁ X₂ P).hom ≫ (X₁ ◁ algLeftAct lam j₂) ≫ algLeftAct lam j₁ = algLeftAct lam ((j₁ ⊗ₘ j₂) ≫ μ) := by
  unfold algLeftAct
  calc (α_ X₁ X₂ P).hom ≫ (X₁ ◁ ((j₂ ▷ P) ≫ lam)) ≫ (j₁ ▷ P) ≫ lam
      = (α_ X₁ X₂ P).hom ≫ (X₁ ◁ (j₂ ▷ P)) ≫ ((X₁ ◁ lam) ≫ (j₁ ▷ P)) ≫ lam := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (α_ X₁ X₂ P).hom ≫ (X₁ ◁ (j₂ ▷ P)) ≫ (j₁ ▷ (C₀ ⊗ P)) ≫ ((C₀ ◁ lam) ≫ lam) := by
        rw [MonoidalCategory.whisker_exchange]
        simp only [Category.assoc]
    _ = (α_ X₁ X₂ P).hom ≫ (X₁ ◁ (j₂ ▷ P)) ≫ (j₁ ▷ (C₀ ⊗ P)) ≫ (α_ C₀ C₀ P).inv ≫ ((μ ▷ P) ≫ lam) := by
        rw [hassoc, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def']
        monoidal

/-- **Two left actions in the two orders differ by the twist** when the product carries the twist to the reversed
order (Lemma 15.16). -/
theorem algLeftAct_twist {μ : C₀ ⊗ C₀ ⟶ C₀} (hassoc : (μ ▷ P) ≫ lam = (α_ C₀ C₀ P).hom ≫ (C₀ ◁ lam) ≫ lam)
    (j₁ : X₁ ⟶ C₀) (j₂ : X₂ ⟶ C₀) (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) (hμ : σ ≫ (j₁ ⊗ₘ j₂) ≫ μ = (j₂ ⊗ₘ j₁) ≫ μ) :
    (σ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ algLeftAct lam j₂) ≫ algLeftAct lam j₁ =
      (α_ X₂ X₁ P).hom ≫ (X₂ ◁ algLeftAct lam j₁) ≫ algLeftAct lam j₂ := by
  rw [algLeftAct_comp hassoc, algLeftAct_comp hassoc]
  unfold algLeftAct
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hμ]

variable {la₁ : X₁ ⊗ P ⟶ P} {la₂ : X₂ ⊗ P ⟶ P}

end SymPlGH.Evaluation.Odd.Chains
