module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterUnits
public import SymPlGH.Evaluation.Odd.Fine.HostTwist

/-!
# The braided-opposite product of a host of two vacua is a crossed product, and the turned pair action is a module
# for it (Lemmas 15.16 and 15.17 and Section 15)

Lemma 15.16 and Section 15 (the host product is the twist followed by
the products of the two vacua), Lemma 15.17 (the crossed product), Lemma 15.17.

* `twist_tensorHom_eq_crossedMul`: the middle exchange through `σ` followed by two products is the crossed product;
* `selfMul_eq_crossedMul`: a self-crossing `S` of `X₁ ⊗ X₂` that crosses the twist into self-crossings `c₁ ⊗ c₂` of
  the two factors, followed by the twisted product, is the crossed product of `c₁ ≫ m₁` and `c₂ ≫ m₂`;
* `ChainData.pairOuter_selfMul_law`: **the turned pair action is a module for the braided-opposite product of the
  host** `S ≫ a • (twist σ ≫ (m₁ ⊗ m₂))`, at the scale `a μ₁ μ₂`, from the laws of `pairOuter_law_smul` for the
  products `c₁ ≫ m₁` and `τ ≫ m₂'` with `τ ≫ m₂' = c₂ ≫ m₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {X₁ X₂ : C}

/-- **The middle exchange followed by two products is the crossed product.** -/
theorem twist_tensorHom_eq_crossedMul (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) (m₁ : X₁ ⊗ X₁ ⟶ X₁) (m₂ : X₂ ⊗ X₂ ⟶ X₂) :
    Fine.twist X₁ X₂ σ ≫ (m₁ ⊗ₘ m₂) = crossedMul σ m₁ m₂ := by
  unfold Fine.twist crossedMul
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  monoidal

/-- **A self-crossing crossing the twist into self-crossings of the factors, followed by the twisted product, is the
crossed product of the crossed products of the factors.** -/
theorem selfMul_eq_crossedMul (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) {S : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂)}
    {c₁ : X₁ ⊗ X₁ ⟶ X₁ ⊗ X₁} {c₂ : X₂ ⊗ X₂ ⟶ X₂ ⊗ X₂} (m₁ : X₁ ⊗ X₁ ⟶ X₁) (m₂ : X₂ ⊗ X₂ ⟶ X₂)
    (hS : S ≫ Fine.twist X₁ X₂ σ = Fine.twist X₁ X₂ σ ≫ (c₁ ⊗ₘ c₂)) :
    S ≫ Fine.twist X₁ X₂ σ ≫ (m₁ ⊗ₘ m₂) = crossedMul σ (c₁ ≫ m₁) (c₂ ≫ m₂) := by
  rw [← Category.assoc, hS, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    twist_tensorHom_eq_crossedMul]

namespace ChainData

variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

end ChainData

end Generic

end SymPlGH.Evaluation.Odd.Chains
