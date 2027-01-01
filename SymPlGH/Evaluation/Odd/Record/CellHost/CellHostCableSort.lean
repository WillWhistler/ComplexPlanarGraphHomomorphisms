module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of a code of the cell read at the pair is the letter cable of its opened code (Lemma 15.17)

Lemma 15.17 (the passage of a code through a word is the cable of its half-passages) and
Section 15.

For a code `c` of the cell and a period above `2`, the half-passage of the opened code at a letter `W` or `Wᵛ` is the
half-passage `letterPassA` (`RNatCell.sortOpened_letterPassA_wire`); with
`RNatCell.hostCable_opened_letterPassA` and `treeCable_ofList`, the reading of the host cable of the code through the
word of a list, with the point moved forward across the word, is the letter cable of the opened code through the
opened word of the list, cut by the reading of the projection at its input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp


variable (c : CellSortCode Y)

/-- **The half-passage of the opened code of a code of the cell at a letter `W` or `Wᵛ` is the half-passage
`letterPassA`.** -/
theorem sortOpened_letterPassA_wire (hper : 2 < period) (b : Bool) :
    (Y.sortOpened c hper).letterPassA (wireDLetter period b) = letterPassA Y c.Pw b (wireDLetter period b) := by
  have ha := isKeptD_shoreDLetter_wire (period := period) b
  have hl : (Charged.letterEquiv period (Charged.chargeOf period (wireDLetter period b))).1 = false := by
    rw [letterEquiv_wire]
  have hlo := letterOf_of_charge (period := period) hper ha (b := b) rfl
  rw [(Y.sortOpened c hper).letterPassA_kept _ ha]
  refine ((c.leftCode hper).passAt_left _ ha hl).trans ?_
  change letterPassA Y c.Pw (letterOf (Charged.keptGradeOf period
    (Charged.chargeOf period (wireDLetter period b)) ha)) (wireDLetter period b) = _
  rw [hlo]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
