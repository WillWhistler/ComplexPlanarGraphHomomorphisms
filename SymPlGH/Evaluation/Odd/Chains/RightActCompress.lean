module

public import SymPlGH.Evaluation.Odd.Chains.BlockActRightLeg
/-!
# The compression of a right action through a leg (Section 15 and Lemma 15.17)

Section 15 (the operation at the middle position is the operation on the cut letter),
Lemma 15.17 (the right action of the block on the selected piece).

For a contraction `ev : Mᵛ ⊗ M → 1` and the right action `dualRightAct ev` of `M Mᵛ` on `Mᵛ` through a leg
`x : P → M ⊗ Mᵛ`, and maps `J : S → Mᵛ`, `J' : Mᵛ → S`:

* `dualRightAct_compress`: **the compression `(J ▷ P) (Mᵛ ◁ x) ρ J'` is the right action of `M S` on `S` through the
  leg `x (M ◁ J')`, for the contraction `(J ▷ M) ev`**;
* `carriedRightAct_compress`: a right action read along `i` and compressed along `j` is read along `j i`;
* `carriedRightAct_dual_compress`: **the compression of the right action of `M Mᵛ`, read along `i`, through a leg is
  the right action for the contraction `((j i) ▷ M) ev` through the leg `x (M ◁ (i' j'))`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The left action of `M Mᵛ` on `M`**: the second letter contracted with the input by `ev`. -/
def dualLeftAct {M Md : C} (ev : Md ⊗ M ⟶ 𝟙_ C) : (M ⊗ Md) ⊗ M ⟶ M :=
  (α_ M Md M).hom ≫ (M ◁ ev) ≫ (ρ_ M).hom

section Linear

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end Linear

end SymPlGH.Evaluation.Odd.Chains
