module

public import SymPlGH.Evaluation.Odd.Chains.ShoreWords

/-!
# The chains of a shore in the word category read as the chains of the shore (Section 44)

Section 15 (the shores read in the word category of their letters) and Section 15 (the chain
`R: P W → W P` and its genuine mate `Rᵛ`): the chain and the mate passages of a shore in the word category are, on
their readings, the chain and the mate passages of the shore.

* `Shores.shoreToWords_chain_hom`, `Shores.shoreToWords_mate_hom`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act' : ActualClass d}

namespace Shores

variable {σ : Type} (Sh : Shores act' σ) (s : σ) (act : ActualClass (dagger Sh.read d))
  (ha : Sh.ShoreActual s act)

/-- **The chain of a shore in the word category reads as the chain of the shore.** -/
theorem shoreToWords_chain_hom :
    (Sh.shoreToWords s act ha).chainPassage.map.hom = (Sh.sh s).S.chainPassage.map :=
  rfl

/-- **The genuine mate of the chain of a shore in the word category reads as that of the shore.** -/
theorem shoreToWords_mate_hom :
    (Sh.shoreToWords s act ha).matePassage.map.hom = (Sh.sh s).S.matePassage.map :=
  rfl

end Shores

end SymPlGH.Evaluation.Odd.Chains.ReadWords
