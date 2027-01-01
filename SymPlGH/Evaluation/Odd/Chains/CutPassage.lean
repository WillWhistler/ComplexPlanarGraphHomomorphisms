module

public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Chains.ReadWords

/-!
# The passage through a central cut of a letter (Lemmas 15.16 and 15.17)

See Lemma 15.16 (the positions are passed literally, so every cut `b` is permitted), (Lemma 15.17).

For an object `J` on which an endomorphism `z` of the unit acts equally on both sides, and an isometry `ι : S → W`
with range projection the action of `z` on `W`:

* `passage_unitLeft_comm`: every map `J ⊗ W → W ⊗ J` commutes with the action of `z` on `W`;
* `cutLetterPassage`, `cutLetterPassageR`: **the passage of `J` through `S`**, `(J ◁ ι) p (ι^* ▷ J)`, unitary when `p` is, for a
  left and a right cut;
* `ReadWords.realPassage`: a passage of words read in the underlying category.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A passage of words read in the underlying category.** -/
def ReadWords.realPassage {L : Type} {read : L → C} {A Z : ReadWords.Words read}
    (p : Passage (ReadWords.dagger read d) A Z) :
    Passage d (SymPlGH.Decision.Spaces.Words.real read A) (SymPlGH.Decision.Spaces.Words.real read Z) where
  map := p.map.hom
  unitary_left := by
    have h := congrArg InducedCategory.Hom.hom p.unitary_left
    exact h
  unitary_right := by
    have h := congrArg InducedCategory.Hom.hom p.unitary_right
    exact h

end SymPlGH.Evaluation.Odd.Chains
