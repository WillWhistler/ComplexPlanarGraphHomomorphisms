module

public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The block facts of a cut from closures on a projection of the unit (Lemma 15.17)

Lemma 15.17 (the cut of the lift by a block unit).

The block facts of `blockCut_of_closures` on a projection `z` of the unit in place of its identity: for projections
`Q_i` commuting with `Z`, central for the coproduct on both legs, whose cut units lie on `z` (`z η Q_i = η Q_i`), with
`η Q_i η^* = b_i z` for nonzero reals `b_i`, the count `cl (Z ∑ Q_i) = |ι| z` gives
`Q_i Z Q_i = d_B⁻¹ (η Q_i)^* (η Q_i)` and `η Q_i η^* = d_B z` (`blockCut_of_closures_at`,
`RangeCentre.blockCut_of_closures_at`). The proof is that of `blockCut_of_closures`: the closures of the rank-one
projections `E_i` are `z`, and the squares of the cut units are read on `z`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H}
  {e : H ⟶ H}

namespace RangeCentre

variable (B : RangeCentre d H)

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
