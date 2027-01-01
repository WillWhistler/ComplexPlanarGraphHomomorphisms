module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMirrorEvalOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOwnCodesMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The evaluation form of the mirror of the passages of the blocks at the cell's own codes
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the cell's own codes the passages of the blocks and the identities of the blocks are natural and the realized form
of each vacuum is the nested cap of the block word cut by its projection, so the readings of the realized passages
satisfy the evaluation form of the mirror of the passages at every block (`RNatCell.cellPassMirrorEval_ownCodes`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.NC

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Lc : RNatSort → LeftOpenedCode S} (hLc : Y.OwnCodes Lc) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
    (openedNewCodes (cellCodes Y Lc) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).points R')
      ((openedNewCodes (cellCodes Y Lc) L).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y Lc) L).G
    (openedNewCodes (cellCodes Y Lc) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

include hLc

/-- **The evaluation form of the mirror of the passages of each block at the cell's own codes**
(Lemmas 15.16 and 15.17): the input `hG` of the commutation of the genuine dual pieces with the whole turned actions. -/
theorem cellPassMirrorEval_ownCodes (b : Bool) :
    CellPassMirrorEval Y (NC) R' X E hK hO (X.adjoinWireDatum_snake R' E) b :=
  cellPassMirrorEval_of Y (NC) R' X E hK hO (X.adjoinWireDatum_snake R' E) b
    (cellNatural_blockPass_ownCodes Y hLc L R' X E b true) (cellNatural_blockPass_ownCodes Y hLc L R' X E b false)
    (cellNatural_blockId_ownCodes Y hLc L R' X E b) (cellVacFormCap_ownCodes Y hLc L R' X E hK hO b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
