module

public import SymPlGH.Assembly.CellsReadersActionOfLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLamHFixCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCutCodesAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionScaled
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsFieldsLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossLLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLamConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The ranked readers of the codes of every cell at the comparison codes on the cut range, from scaled legs

Lemma 15.17 (the special-product scale of the action of `J` by the two legs, kept in the
action), Sections 13 and 15.

At the comparison codes on the cut range (`jCutCompEvery`), the action of the comparison codes by `c` times the legs of
the chart of the host letters, `c` a real value of a nonzero element of the field at every cell, has the parts of the
action of the comparison codes (`RNatCell.cellReadersActionParts_ofCutScaled`) when it is a natural dagger action by
slices, with the counit traces of the slices and the right traces of the places at the block units
(`RNatCell.JScaledPlaceActionsAt`, `RNatCell.JScaledTraceCounitsAt`, `RNatCell.JScaledPairCopiesAt`); over every cell
this gives the ranked readers of the codes of every cell at the comparison codes on the cut range
(`cellsRankedReadersAct_ofCutScaledLegs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd Word
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.EActY Notation.AlphY

/-- **The action of the comparison codes by `c` times the legs of the chart of the host letters is a natural dagger
action by slices** (Lemma 15.17). -/
def JScaledPlaceActionsAt (hw : Y.JLegsWords Dt) (c : ℂ) : Prop :=
  ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
    (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) j)

variable {Y}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
