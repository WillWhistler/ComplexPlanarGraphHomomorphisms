module

public import SymPlGH.Evaluation.Odd.Chains.BalancedPlainRead
public import SymPlGH.Evaluation.Odd.Chains.EndPairMid
public import SymPlGH.Evaluation.Odd.Chains.ProbeDescent
public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra

public import SymPlGH.Evaluation.Odd.Chains.RealizedMidCapsCarry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right middle caps against a realized descended probe carried along a map of the wire (Lemma 15.16 and Section 15)

Lemma 15.16 and Section 15 (the vacuum host), Section 15.

* `legActR_of_rightE`: caps read as a passage, a leg and a scalar multiple of a right action are the host action
  `legActR` with the scaled leg and a unit leg;
* `BimCat.midCaps_carry_legActR`: **the right middle caps in the words of `Y` against the realized probe carried along
  `j : M → Y`** are the host action of `Y Yᵛ` through `(j^* ▷ P) c̄⁻¹ χ^* (D ◁ j)` with the legs `(c F (j ⊗ j̄), η)`;
* `BimCat.midCaps_carry_corner`: the same after the descent of a map `g` commuting with the host passage, on a corner.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end Generic

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Linear

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

variable (M : BimCat F)

end BimCat

end SymPlGH.Evaluation.Odd.Chains
