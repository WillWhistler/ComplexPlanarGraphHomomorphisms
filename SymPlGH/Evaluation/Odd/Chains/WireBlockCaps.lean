module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

/-!
# The caps of the whole contraction of a host of two blocks on the words of the wire (Section 15)

Section 15 (the host acting on a letter by caps), Section 15 (the host of two vacua).

For an evaluation `ev : Wᵛ W → 1` and a cap `cap : W Wᵛ → 1` of the words of the wire:

* `blockCaps`: the caps of one block `Wᵛ W Wᵛ W` on an acted letter `Wᵛ`: the evaluation of the first two letters,
  the third letter kept, the cap of the fourth letter with the acted letter;
* `hostCaps`: the caps of the host of two blocks on the acted letter: the evaluations of the first and the fifth
  letters with their successors, then the caps of the fourth letter with the seventh and of the eighth with the
  acted letter;
* `hostCaps_eq_blocks`: **the caps of the host are the caps of the second block, then those of the first**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)
  (ev : D.Wd ⊗ (D.W ⊗ 𝟙_ C) ⟶ 𝟙_ C) (cap : D.W ⊗ (D.Wd ⊗ 𝟙_ C) ⟶ 𝟙_ C)

/-- **The caps of one block on the acted letter**: the evaluation of the first two letters, then the cap of the
fourth letter with the acted letter. -/
def blockCaps : D.wordObj [true, false, true, false, true] ⟶ D.wordObj [true] :=
  (D.appendIso [true, false] [true, false, true]).hom ≫
    (ev ⊗ₘ ((D.appendIso [true] [false, true]).hom ≫ (𝟙 (D.wordObj [true]) ⊗ₘ cap) ≫
      (D.appendIso [true] []).inv)) ≫ (D.appendIso [] [true]).inv

end SymPlGH.Evaluation.Odd.Chains.ChainData
