module

public import SymPlGH.Evaluation.Odd.Chains.RealizedHostVacCarry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The direct right action of a realized probe on the wire (Lemmas 15.16 and 15.17)

See Lemma 15.16 (the probe realized in `Wᵛ W Wᵛ W`), Lemma 15.17 (the host acts by its half-passage and the left
action on `S`), Lemma 15.17 (the operation on the cut `S_c`), Lemma 15.16 (the Morita factor).

* `leftActE`: the left action of `W ⊗ Wᵛ` on `W` by a cap `Wᵛ W → 𝟙`;
* `blockActR`: **the right action on `W` of an element of `Wᵛ W Wᵛ W`**: the input `W` capped with the first letter, the
  last pair capped, the second letter the output;
* `blockActR_realizeOf`: the block action of a realized element is the plain reading, the chart on `D`, and the left
  action: `blockActR (realizeOf ι F) = plainRead ι (F ▷ W) leftActE`;
* `BimCat.leftActE_dualEnd`, `BimCat.blockActR_probe_carry`: at a descended probe carried along `j : M → Y`, the block
  action is the Morita passage `(j^* ▷ P) c̄⁻¹ χ^* (D ◁ j)`, the leg `c F (j ⊗ j̄)` and the left action of `Y Yᵛ`;
* `BimCat.dualEv_cut`, `BimCat.leftActE_cut`, `BimCat.directAct_cut`: **the direct action cut by `i : S → W`** is the
  direct action of `S Sᵛ` through `(i ▷ H) q (D ◁ i^*)` with the leg `G (i ⊗ ī)^*`, when the `Wᵛ` of `G` is cut by
  `i^* i`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat
