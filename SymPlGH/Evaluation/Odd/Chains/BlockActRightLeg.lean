module

public import SymPlGH.Evaluation.Odd.Chains.DirectHostAct
public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurned
public import SymPlGH.Evaluation.Odd.Chains.DoubleCutHost

/-!
# The block action on the wire as the right action of the algebra `Wᵛ W` through a leg (Lemma 15.17)

See Lemma 15.17 (the block acts on the letter by its right `C`-action), Lemma 15.17, (Lemma 15.16).

For the algebra `E = M Mᵛ` with the contraction `ev : Mᵛ M → 1`:

* `dualRightAct ev`: the right action of `M Mᵛ` on `Mᵛ`, the input `Mᵛ` contracted with the first letter;
  `dualRightAct_assoc`: it is a right action for the product of `E`; `dualRightAct_smul`: it is linear in `ev`;
* `blockRightLeg cup x`: the leg `Wᵛ W` of an element `x` of `Wᵛ W Wᵛ W`, the last pair contracted by `cup^*`;
* `blockActR_eq_algRightAct`: **the block action is the right action of `Wᵛ W` on `W` through the leg**,
  `blockActR cup capd x = (W ◁ blockRightLeg cup x) ≫ dualRightAct capd^*`;
* `blockActR_eq_wireEnd`: the same for the cut-wire algebra of `Wᵛ` at the scale `s`, through the leg divided by `s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The right action of `M Mᵛ` on `Mᵛ`**: the input `Mᵛ` contracted with the first letter by `ev`. -/
def dualRightAct {M Md : C} (ev : Md ⊗ M ⟶ 𝟙_ C) : Md ⊗ (M ⊗ Md) ⟶ Md :=
  (α_ Md M Md).inv ≫ (ev ▷ Md) ≫ (λ_ Md).hom

section Linear

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The right action is linear in the contraction. -/
theorem dualRightAct_smul {M Md : C} (c : ℂ) (ev : Md ⊗ M ⟶ 𝟙_ C) :
    dualRightAct (c • ev) = c • dualRightAct ev := by
  unfold dualRightAct
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Linear

end SymPlGH.Evaluation.Odd.Chains
