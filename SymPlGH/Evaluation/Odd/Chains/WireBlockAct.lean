module

public import SymPlGH.Evaluation.Odd.Chains.WireBlockCaps
public import SymPlGH.Evaluation.Odd.Chains.HostActionSplit

/-!
# The action of a host of two blocks on the acted letter by the caps of the wire (Section 15)

Section 15.

For maps `it : Ht → Wᵛ W Wᵛ W` and `jf : Hf → Wᵛ W Wᵛ W` of two blocks into the words of the wire:

* `blockAct`: the action of a block on the acted letter `Wᵛ` by the caps of one block (`blockCaps`);
* `hostCaps_act_eq`: **the action of the pair `Ht ⊗ Hf` by the caps of the host is the action of the pair of blocks**
  (`blockPairAct`): the block `Hf` acts first, then the block `Ht`.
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

/-- **The action of a block on the acted letter** by the caps of one block. -/
abbrev blockAct {Hb : C} (i : Hb ⟶ D.wordObj [true, false, true, false]) : Hb ⊗ D.wordObj [true] ⟶ D.wordObj [true] :=
  (i ▷ D.wordObj [true]) ≫ (D.appendIso [true, false, true, false] [true]).inv ≫ D.blockCaps ev cap
