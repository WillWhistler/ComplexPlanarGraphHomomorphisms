module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsReadersOne
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersOnePoint
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The parts of the action of the comparison codes of a cell from the legs of a chart (Lemma 15.17)

Lemmas 15.16 and 15.17.

The comparison codes of the two fused letters act by the action with the pin moved of the legs of a chart
`χ : H → W Wᵛ` (`RNatCell.cellLegsAct`): on the first fused letter directly, on the second read along the source. When
the opened words of the comparison codes are that of `H H`, the chart is actual and carries its slot conjugates, and
every new code is realized and bridged with its half-passages read along the source, this action has algebraic
entries, an actual coaction of its adjoint slices and natural slices. When the action of the points is also that by
the legs of an actual chart `χ'` crossing the right actions of the blocks, with the strands natural for its right
leg, fixed by the position at its output, on a word in the wire, it is an action by legs. With the natural
dagger action, the counit traces of the slices and the right traces of the places at the block units it gives the
parts of the action of the comparison codes (`RNatCell.cellReadersActionParts_of_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open ComplexRecordData (carriedFibre)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.Lp Notation.LObjY Notation.EActY Notation.AlphY

/-- The action by the legs of a chart at `0`. -/
theorem cellLegsAct_zero (Dt : RNatSort → OpenedCode S) {H : Detectors.Alpha.AWords (LObjY)}
    (χ : H ⟶ cellW Y ⊗ cellWv Y) (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) :
    Y.cellLegsAct Dt χ hw 0 = cellPinActOn Y (hw 0) (cellLegR Y χ) (cellLegL Y χ) :=
  rfl

/-- The action by the legs of a chart at `1`. -/
theorem cellLegsAct_one (Dt : RNatSort → OpenedCode S) {H : Detectors.Alpha.AWords (LObjY)}
    (χ : H ⟶ cellW Y ⊗ cellWv Y) (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) :
    Y.cellLegsAct Dt χ hw 1 = openedActOne D (cellPinActOn Y (hw 1) (cellLegR Y χ) (cellLegL Y χ)) :=
  rfl

variable {Y}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
