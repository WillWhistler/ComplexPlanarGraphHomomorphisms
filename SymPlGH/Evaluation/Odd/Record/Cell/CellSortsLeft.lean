module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSelfPass

/-!
# The codes of a cell at the sorts, given at their left letters (Lemma 15.17)

Lemma 15.17 (the codes of the cell at their opened words), Lemma 15.17
(the grade code and the code of the centre), Lemma 15.17 (the comparison codes).

* `cellSorts`: the codes of the cell at the sorts, the grade code (`gradeSortCode`), the code of the centre
  (`centreSortCode`) and two comparison codes;
* `sortsLeft`: codes of the cell at the sorts at their left letters, at a period above `2`;
* `sortsLeft_centre`: at the codes of the cell, the code at the centre is the code of the centre at its left letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

section Sorts

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

/-- The codes of the cell at the sorts given at their left letters, at a period above `2`. -/
abbrev sortsLeft : RNatSort → LeftOpenedCode S := fun t => (sc t).leftCode hper

end Sorts

section Cell

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y)

/-- **The codes of the cell at the sorts** (Lemma 15.17): the grade code, the code of the
centre and the comparison codes of the two fused letters. -/
noncomputable def cellSorts : RNatSort → CellSortCode Y
  | .grade => Y.gradeSortCode Hg
  | .centre => Y.centreSortCode Hz
  | .comp j => comp j

end Cell

end RNatCell

end SymPlGH.Evaluation.Odd.Record
