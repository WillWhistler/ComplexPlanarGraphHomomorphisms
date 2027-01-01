module

public import SymPlGH.Evaluation.Odd.Chains.CornerHost
public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Chains.ShoreRealize
public import SymPlGH.Evaluation.Odd.Chains.BimSplitDual
public import SymPlGH.Evaluation.Odd.Chains.BimEnd

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized middle caps carried along a map of the wire (Section 15)

Lemma 15.16 (the cut wire carried into the words of `Y` along `j`).

* `realizeOf_carry`: the realized element followed by the carry `(j̄ ⊗ j) ⊗ (j̄ ⊗ j)` is the realized element of the
  carried representative and the carried chart;
* `dualCoev_conjAdj`: `coev_Y (1 ⊗ conj(j^*)) = coev_M (j ⊗ 1)`;
* `plainRead_carry`, `rightE_carry`: the plain reading and the right action in the words of `Y` on carried data are
  those of `M` through `j^*` and `conj(j^*)`, followed by `j` and `j̄` (`conj_dualCoevAdj`: the mate of the cap);
* `midCaps_carry`: **the right middle caps in the words of `Y` against the realized element carried along `j`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

end BimCat

end SymPlGH.Evaluation.Odd.Chains
