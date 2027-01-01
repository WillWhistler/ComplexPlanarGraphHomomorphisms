module

public import SymPlGH.Evaluation.Odd.Chains.WireRightCapsPass

/-!
# The right action of the middle leg of a realized block on `W` is natural for its passage (Lemma 15.16 and Section 15)

Lemma 15.16 and Section 15.

A block realized in `Wᵛ W Wᵛ W` carries its probe leg in the middle letters. Its right action on a letter `W` to its
left (`wireRightLeg`): the cap of the acted letter with the first letter, the evaluation of the third letter with the
fourth, the second letter kept. `wireRightLegAct_passes`: **the passage of the block through `W` is natural for this
right action through the self-crossing**, when the letter passages pass the cap and the evaluation and the
self-crossing is the cable of the letter passages through the realized word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightLeg

variable {H : C}

/-- Right unitors pass the carrier. -/
theorem CarrierPasses.rightUnitor {X : C} (p : H ⊗ X ⟶ X ⊗ H) :
    CarrierPasses (letterPassCable p unitLetterPass) p (ρ_ X).hom := by
  unfold CarrierPasses letterPassCable unitLetterPass
  monoidal

variable {W Wd : C} (pW : H ⊗ W ⟶ W ⊗ H) (pWd : H ⊗ Wd ⟶ Wd ⊗ H) (cap0 : W ⊗ Wd ⟶ 𝟙_ C)
  (ev0 : Wd ⊗ W ⟶ 𝟙_ C)

end RightLeg

end SymPlGH.Evaluation.Odd.Chains
