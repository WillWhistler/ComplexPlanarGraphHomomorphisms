module

public import SymPlGH.Assembly.CellsReadersActionOfScaledLegsCut
public import SymPlGH.Assembly.CellsReadersActionOfLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionLegs
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsCopyMovesAt
public import SymPlGH.Evaluation.Odd.Record.CarriedTraceRightFibres
public import SymPlGH.Evaluation.Odd.Record.PairScalarTrace
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersNatural
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Evaluation.Odd.Record.CarriedSpanTraces
public import SymPlGH.Evaluation.Odd.Record.CarriedSpanOpened
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCounit
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCount
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceGramRays
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutScale
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMatrixUnits
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePinTrace
public import SymPlGH.Algebra.Super.Split
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.CompJPointInputsOn
public import SymPlGH.Evaluation.Odd.Codes.PlaceKroneckerFaithful
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordCodeLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsFaithfulOne
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagTransports
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortDiag
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCounit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsFieldsLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossLLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLamConj
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The readers of the comparison codes from a faithful scaled action natural for the passages
# See Lemma 15.17.

Section 15 and Lemma 13.1.

At old codes whose comparison codes are opened on any sub-code (no realization of the comparison codes is used), for
`c` times the action by the legs of the chart of the host letters, `c` a real value of a nonzero element of the field:

* `RNatCell.JScaledNaturalAt`: the scaled slices are natural for the passages of every code through the carrier of the
  pair;
* `RNatCell.cellReadersActionParts_ofNatural`: the parts of the action from the place actions, their counit traces,
  the right traces at the block units and the naturality, the chart through `Λ` crossing the right actions of the
  blocks;
* `RNatCell.cellReadersAct_ofFaithfulJScale`: **the ranked readers of the comparison codes** from the place actions,
  the naturality, a faithful action (which gives the independence of the slices modulo the support), the count of the
  points and a spanning family of the carried fibres.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ComplexRecordData (carriedFibre)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

open scoped Notation.LObjY Notation.EActY

/-- **The scaled slices are natural for the passages of every code through the carrier of the pair.** -/
def JScaledNaturalAt (hw : Y.JLegsWords Dt) (c : ℂ) : Prop :=
  ∀ j t, PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
    ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j)))
    (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) j))

variable {Dt}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
