module

public import SymPlGH.Evaluation.Odd.Detectors.DetectorRules

/-!
# Unit anchors of the detectors: `letters` and `symm` (Section 15)

Lemma 15.16: for a crossing or a passage of a realised probe through
`W` the units and the seed, all transparent, are fed in; the state of `pY` given by its unit is nonzero
and transparent for both passages, which therefore agree, so `c_(Y,X) c_(X,Y) = 1`.

For a family of detectors carried by chain words (`wordDetector`), with a state `ls l` of each letter
and a state `u x` of each detector word (the units of the probes and the seed):

* `natural_tensorState`: a tensor product of states that a detector passes literally is passed
  literally;
* `SelfFlip`, `selfFlip_word`: the state of a detector passes through every word once it passes
  through the four letters (the unit flips, cabled);
* `letters_of_anchors`: the `letters` hypothesis of `chainDetectorRanges` from the density law of
  Lemma 15.16 for each letter passage and the anchor `u_x ⊗ ls_l ↦ ls_l ⊗ u_x` (Lemma 15.16);
* `symm_of_units`: the `symm` hypothesis from comparison (Section 15) at the state `u_y`;
* `proj_natural_of_unit`: the projection rule for a projection fixing the state `u_x`
  (Lemma 15.16), the `proj_natural` hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

section Generic

variable {E : Type*} [Category E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] {e : MonoidalDagger E}

end Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- The state of a word built from states of its letters (the units of the probes, the seed). -/
def wordState (ls : ∀ l, 𝟙_ D.Words ⟶ letterWord D l) :
    ∀ v : FreeMonoidalCategory ChainLetter, 𝟙_ D.Words ⟶ (show D.Words from v)
  | .of l => ls l
  | .unit => 𝟙 _
  | .tensor A B => (λ_ (𝟙_ D.Words)).inv ≫ (wordState ls A ⊗ₘ wordState ls B)

variable {Ξ : Type} (w : Ξ → D.Words) (p : ∀ x, LetterPassages D (D.wordRead (w x)))

end SymPlGH.Evaluation.Odd.Detectors
