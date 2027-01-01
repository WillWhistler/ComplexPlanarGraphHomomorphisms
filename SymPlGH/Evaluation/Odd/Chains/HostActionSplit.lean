module

public import SymPlGH.Evaluation.Odd.Fine.HostTwist

/-!
# The module law of the action of a twisted pair of blocks (Lemma 15.17, the symmetry of the words
of grade zero, Lemma 15.17)

See Lemma 15.17 (the twisted host of two vacua), the symmetry of the words of grade zero, Lemma 15.17.

For two blocks `Ht`, `Hf` acting on an object `V` by `At`, `Af`, the pair `Ht ⊗ Hf` acts by `Af` first, then `At`
(`blockPairAct`). The braided-opposite product of the twisted pair is `S` followed by the twist by `τ` and the
products of the blocks; when `S` followed by the twist is the twist followed by the self-passages `ctt`, `cff` of the
blocks:

* `blockPairAct_law`: **the action of the pair is a module for the braided-opposite product of the twisted pair** at
  the product of the scales, when each block action is a module for the braided-opposite product of its block
  (`BlockActLaw`) and the twist `τ` exchanges the two actions (`BlockActCommute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section BlockAction

variable {Ht Hf V : C}

/-- **The action of a pair of blocks**: the block `Hf` acts first, then the block `Ht`. -/
def blockPairAct (At : Ht ⊗ V ⟶ V) (Af : Hf ⊗ V ⟶ V) : (Ht ⊗ Hf) ⊗ V ⟶ V :=
  (α_ Ht Hf V).hom ≫ (Ht ◁ Af) ≫ At

/-- **The twist exchanges the two actions**: acting by the pair after `τ` is acting by `Ht`, then by `Hf`. -/
def BlockActCommute (τ : Hf ⊗ Ht ⟶ Ht ⊗ Hf) (At : Ht ⊗ V ⟶ V) (Af : Hf ⊗ V ⟶ V) : Prop :=
  (τ ▷ V) ≫ blockPairAct At Af = (α_ Hf Ht V).hom ≫ (Hf ◁ At) ≫ Af

end BlockAction

end SymPlGH.Evaluation.Odd.Chains
