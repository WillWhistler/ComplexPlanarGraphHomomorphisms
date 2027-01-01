module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMirrorMate
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacFormCap
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCapRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentFields
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPositionNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelfMate

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixRecord
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mirror of each turned block action of the cell at every vacuum (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The cap of the pairing of `dᵛ` with `d` by the cup and cap of `dᵛ` is the cap `capDual` of `d dᵛ`
(`RecordDatum.OPairing.dualLetter_evaluation`), and for pivotal bends the adjoint of the cup of `d` is that cap
(`RecordDatum.OPairing.ofLetter_coevaluation_adjoint`). At the cell's own codes, with the mirror of the passages of the
blocks (`RNatCell.cellPassMirror_vacua`, from the agreement of the bends of the realized passages) and that of the
charts (`RNatCell.cellChart_hchart_own'`), the adjoint of the mate of the turned right action of each block on `dᵛ` is
the turned left action of the same block on `d` at every vacuum whose passages and charts are the slot twists of the
realized ones (`RNatCell.cellTurnBlockMirrorSame_own`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

namespace OPairing

/-- **The cap of the pairing of the dual of a letter with the letter is the cap `capDual`.** -/
theorem dualLetter_evaluation (snake : R.Snake) (d : Fin R.letters) (hdd hdd' : R.dual (R.dual d) = d) :
    (dualLetter laws snake d hdd).P.evaluation' = wordRd laws (capDual laws d hdd') :=
  (dualLetter laws snake d hdd).hcap

/-- **The adjoint of the cup of a letter is the cap of the pairing of its dual with it**, for pivotal bends. -/
theorem ofLetter_coevaluation_adjoint (hp : R.PivotalBends') (snake : R.Snake) (d : Fin R.letters)
    (hdd : R.dual (R.dual d) = d) :
    (wordDagger laws).adjoint (ofLetter laws snake d).P.coevaluation' =
      (dualLetter laws snake d hdd).P.evaluation' := by
  have e : oadj laws (ocup laws d) = (dualLetter laws snake d hdd).cap :=
    eq_of_heq ((oadj_ocup_heq_ocap (laws := laws) hp d (R.dual d) rfl).trans
      (heq_ocast _ rfl (ocap laws (R.dual d))).symm)
  rw [(dualLetter laws snake d hdd).hcap, ← e, wordRd_oadj laws (obimod_ocup laws d)]
  rfl

end OPairing

end RecordDatum

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.NO_2 Notation.Rn Notation.RLaws Notation.Rb_3 Notation.lawsb_3 Notation.cw Notation.snk
  Notation.snb Notation.Ob_3 Notation.DW_EW_etc Notation.O₂n_PBn

set_option hygiene false in
set_option quotPrecheck false in
local notation "O₁b" => RecordDatum.OPairing.ofLetter (lawsb) (snb) (cw true)

set_option hygiene false in
set_option quotPrecheck false in
local notation "O₂b" => RecordDatum.OPairing.dualLetter (lawsb) (snb) (cw true) rfl

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y)
  (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).readers R')))
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).G
    (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

include hbr

end RNatCell

end SymPlGH.Evaluation.Odd.Record
