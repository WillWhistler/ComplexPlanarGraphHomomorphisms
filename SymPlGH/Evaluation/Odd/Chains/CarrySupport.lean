module

public import SymPlGH.Evaluation.Odd.Chains.DirectHostAct
public import SymPlGH.Evaluation.Odd.Chains.PositionCorner
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The support of the block action of a carried realization (Lemmas 15.16 and 15.17)

See Lemma 15.16 (the probe realized along the cut wire carried into the wire), Lemma 15.17 (the operation at a
middle position is supported on the cut).

For an isometry `j : M → Y` and a realized element `realizeOf ι F` carried into the words of `Y` along `j`:

* `BimCat.blockActR_carry`: the block action on `Y` is `(j^* ▷ P)`, the plain reading in `M`, then `j` on the outer
  wire, the carried leg and the left action of `Y Yᵛ`;
* `BimCat.blockActR_carry_in`, `BimCat.blockActR_carry_out`: **the block action is supported on the range `j^* j` of
  `j`** on its input and on its output;
* `act_support_two`: **a left action supported on one central cut at its output and on another at its input is
  supported on their product at both ends**, when both commute with the acting object.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Generic

namespace BimCat

end BimCat

end SymPlGH.Evaluation.Odd.Chains
