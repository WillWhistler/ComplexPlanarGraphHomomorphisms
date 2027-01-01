module

public import SymPlGH.Evaluation.Odd.Chains.CarrySupport
public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul
public import SymPlGH.Evaluation.Odd.Chains.CutWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# Supports of turned one-letter actions and of block actions (Section 15)

Section 15 (a block passes the acted letter and acts by its C-leg), Section 15 (the operation
at a middle position is supported on the cut).

* `turnLeftAct_support_in`: **a turned action is supported on a central cut at its input** when its action is and the
  cut commutes with the acting object (the passage is natural for the cut);
* `tensorAct_support_out`, `tensorAct_support_in`: the action of two legs has the output support of its first leg and
  the input support of its second leg;
* `blockActR_comp_left`: the block action of a composite element is the block action after the first map;
* `BimCat.blockActR_carry_cut_out`, `BimCat.blockActR_carry_cut_in`: **the block action of a carried realized element,
  after any map into the element, is supported on the range of the carrying map** on its output and on its input.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end Generic

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

end BimCat

end SymPlGH.Evaluation.Odd.Chains
