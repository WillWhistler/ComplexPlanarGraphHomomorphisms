module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The strand of a vacuum lift passes a map of words natural for the cabled lift passages (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage `r_T` of a lift through a word, and the square
`r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T` of its rules),
Lemma 15.17 (the maps defining the representative of a chain are natural for the
passages of another copy).

At the cell of a support pair (`RNatCell`), the strand of the vacuum lift `x` passes through a word `U` over the
realized alphabet by the compressions of the cabled passages of the lift through the realization words of the letters.
`strand_natural_of_wordNatural`: a map `f : U ⟶ U'` of words over the alphabet whose realization satisfies the
square for the word passages of the lift, `r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T`, is natural for the strand: the square
`(Xl ◁ f) ≫ pass U' = pass U ≫ (f ▷ Xl)` holds in the words over the alphabet. It is the transfer of naturality along
the realization (`Realized.relates_of_realize`), the word passages of the lift being the cabled passages of its letter
passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2

/-- **The strand of a vacuum lift passes a map of words natural for the word passages of the lift** (Lemma 15.16,
the square of its rules on words; Lemma 15.17, the naturality of a chain for the passages of another copy): if the
realization of `f : U ⟶ U'` satisfies
`r_{T'}(1_X ⊗ f) = (f ⊗ 1_X) r_T` for the word passages of the vacuum lift `x`, then
`(Xl ◁ f) ≫ pass U' = pass U ≫ (f ▷ Xl)` for the strand of `x`. The passages of the strand are the compressions of
the cabled letter passages of the lift, which are its word passages; the square is the transfer of naturality along
the realization. -/
theorem strand_natural_of_wordNatural (x : Bool) {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U')
    (hf : Detectors.WordNatural ((LiftsY) x).wordPassage ((AlphY).realize f.hom)) :
    (cellLiftLetter Y x ◁ f) ≫ (StrandY x).pass U' = (StrandY x).pass U ≫ (f ▷ cellLiftLetter Y x) :=
  InducedCategory.hom_ext ((AlphY).relates_of_realize ((FamY).rule x) f.hom hf)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
