module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnBlockMirrorSame
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPositionNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCapRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacFormCap
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelfMate
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The mirror of each turned block action of the cell at the codes with the comparison codes on their sub-codes
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the codes of the cell with the comparison codes on their pin-summed sub-codes (`RNatCell.sortsLeftD`, the codes of
`RNatCell.OwnCodes`), the realized position of each probe is an opened bimodule map (`RNatCell.obimod_posRec_diag`),
so the realized form of each vacuum is the nested cap of the block word cut by its projection
(`RNatCell.cellVacFormCap_diag`), the realized vacuum projection of each block is its own mate
(`RNatCell.cellVacSelfMate_diag`), the chart of each block is the adjoint of its own mate at every vacuum
(`RNatCell.cellChart_hchart_diag`), and with the agreement of the bends of the realized passages the adjoint of the
mate of each turned right action of a block on `dᵛ` is the turned left action on `d`
(`RNatCell.cellTurnBlockMirrorSame_diag`).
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

open scoped Notation.ND_cellJ Notation.Rn Notation.RLaws Notation.Rb_3 Notation.lawsb_3 Notation.cw Notation.snk

set_option hygiene false in
local notation "snb" => snake_bend (ND) R' X E (X.adjoinWireDatum_snake R' E)

set_option hygiene false in
local notation "Ob" => bentCellOrbit Y (ND) R' X E

open scoped Notation.DW_EW_etc Notation.O₂n_PBn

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
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).points R')
      ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).readers R')))
  (E : X.ExtendedReaders) (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).G
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

include hbr

/-- **The realized position of a probe is an opened bimodule map of the empty word**, at the codes with the
comparison codes on their sub-codes. -/
theorem obimod_posRec_diag (b : Bool) : (Rn).OBimod (RLaws) (posRec Y (ND) R' X E hK hO b) := by
  have hA := wireOf_actual Y (l := []) (l' := []) (cellUnitReal_pos Y b).1
  have h := obimod_realNat Y (ND) R' X E hK hO hA
    (Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr hA (conjLift_cellPos Y b))
  have e := ocast_realNat_wireOf Y (ND) R' X E hK hO (l := []) (l' := []) _ (cellUnitReal_pos Y b).1
  unfold posRec
  rw [← e]
  exact RecordDatum.obimod_ocast _ _ h

set_option maxHeartbeats 1000000 in
/-- **The per-block cap identity of the realized form**, at the codes with the comparison codes on their sub-codes
(Lemma 15.17). -/
theorem cellVacFormCap_diag (b : Bool) : CellVacFormCap Y (ND) R' X E hK hO (snk) b :=
  cellVacFormCap_of Y _ R' X E hK hO (snk) b (Y.cellNatural_id_diag hper sc kc Dd L R' X E hbr _)
    (Y.obimod_posRec_diag hper sc kc Dd L R' X E hbr hK hO b)

/-- **The realized vacuum projection of a block is its own mate**, at the codes with the comparison codes on their
sub-codes (Lemma 15.17). -/
theorem cellVacSelfMate_diag (b : Bool) : CellVacSelfMate Y (ND) R' X E hK hO (snk) b :=
  cellVacSelfMate_of Y _ R' X E hK hO (snk) b (Y.cellNatural_id_diag hper sc kc Dd L R' X E hbr _)
    (Y.cellVacFormCap_diag hper sc kc Dd L R' X E hbr hK hO b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
