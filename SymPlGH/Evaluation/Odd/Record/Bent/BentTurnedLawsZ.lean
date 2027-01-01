module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestCorner
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersSlotsMates
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurnedComm
public import SymPlGH.Evaluation.Odd.Record.OwnCodesDiag
public import SymPlGH.Evaluation.Odd.Record.MatesCommMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireSymmHost
public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceSupportsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The laws of the turned pair actions at head cuts refined by the turned action of the centre
(Lemmas 15.17, 15.19 and 15.24)

Lemmas 15.16, 15.17, 15.19 and 15.24.

At head cuts refined by the turned action of the centre (`RNatCell.CentreCutsTurned`, `RNatCell.CentreCutsTurnedComm`)
the laws of the turned pair actions at every corner (`RNatBentTurnedLawsZ`) follow from the module laws of the whole
turned actions and the commutation of the cut readers with the whole turned left and right actions
(`rnatBentTurnedLawsZ_of`). With the copy cut data of the copies of the centre and the positions of the points they
give the facts of the frame parts (`rnatBentFrameRest_of_partsZ`, `rnatBentFrameRest_of_producersZ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC Notation.PremC_2

/-- **The laws of the turned pair actions at every corner at the cell's own codes whose head cuts are refined by the
turned action of the centre** (Lemma 15.17): `RNatBentTurnedLaws` with
`RNatCell.CentreCutsTurned` and `RNatCell.CentreCutsTurnedComm` (`RNatCell.BentCellPremises.TurnedLaws`). -/
def RNatBentTurnedLawsZ : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
  (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L), cell.OwnCodes Lc →
  RNatCodes cell (NpC) →
  ∀ (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
    (hLz : Lc RNatSort.centre = RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell)
      (RNatCell.centreLetterPasses cell) hper Hz)
    {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈
        X.L.complexEmbedding.range)
    (H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts)
    (HL : H.Legs) (LR : H.LegReads HL)
    (hHA : cell.HeadsAtOpened rfl R' X
      (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)) H HL LR)
    (_hcnt : ((X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).headPieces H).CountsAt
      (cell.hostDB : X.L.K))
    (_hHZ : cell.CentreCutsTurned L H) (_hHZc : cell.CentreCutsTurnedComm L H)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
    (hD : cell.OwnDiagIn Lc Cd X.L)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair)
    (hN : ∀ b, RNatCell.CellNatural cell (NC) R' X (EbC)
      (RNatCell.cellPassMap cell (RNatCell.hostLetterPassesWhole cell) b))
    (hNe : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.eOf (KWC)))
    (hNm : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.muOf (KWC)))
    (hNu : RNatCell.CellNatural cell (NC) R' X (EbC) (RNatCell.CellWordCode.uOf (KWC)))
    (hZ : (NC).G.code RNatSort.centre = (RNatCell.zWordCode cell).codeR)
    (hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
    (hNB : RNatCell.BlockPassesNatural cell (NC) R' X (EbC))
    (hNC : RNatCell.ChartsNatural cell (NC) R' X (EbC))
    (hnat : RNatCell.ChartTwistsNatural cell (NC) R' X (EbC) hK hO)
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC))
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd),
  (fun B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO =>
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hpiece : B.data.PieceTypes)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
    hc).TurnedLaws
    (RNatCell.CellBentData.premises_pieceTypes rd hδ B.data hsupp (B.data.readers rd hδ hsupp hw)
      (B.data.physVacua rd hδ hav hsupp hc₀) hc hpiece)) (BIX)

/-- **The facts of the frame parts at the cell's own codes from their parts, at head cuts refined by the turned
action of the centre** (Section 15). -/
theorem rnatBentFrameRest_of_partsZ (hcut : RNatBentCopyCuts) (hpos : RNatBentPiecePositions)
    (hturn : RNatBentTurnedLawsZ) : RNatBentFrameRest := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hHZ hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat
  have hLc' := RNatCell.OwnCodesJ.to_own_codes hLc
  have hcd := kapp% (@hcut) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc' hNc hper Hz hLz Cd k'
    R' X hmem H HL LR hHA hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore
  have Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC) := by
    kernel_exact kapp% (@RNatCell.CellBentRest.of_copyCuts) q P Rp D (2 ^ s) (inferInstance : NeZero (2 ^ s)) pair S
      C finite inR inL cell (NC) (NpC) Cd k' R' X (EbC) hK hO RNatSort.centre hZ (hFC) hNm hcd
  refine ⟨?_, fun rd hδ hc hw hc₀ => ?_⟩
  · kernel_exact Rr
  kernel_exact kapp% (@cornerParts_of_positions_turnedLaws) q P Rp D s C finite pair inR inL S cell Lc L (@J) Cd k' R' X
    hmem H HL LR hK hO hav hsupp
    (kapp% (@RNatCell.bentInputsOf) q P Rp D s C finite pair inR inL S cell Lc L (@J) hper Hz hLz Cd k' R' X hmem H HL
      LR hHA hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr)
    (kapp% (@hpos) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc' hNc hper Hz hLz Cd k' R' X hmem
      H HL LR hHA hcnt hHZ hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr)
    (kapp% (@hturn) q P Rp D s C hs finite roots pair inR inL S cell Lc L (@J) hLc' hNc hper Hz hLz Cd k' R' X hmem
      H HL LR hHA hcnt hHZ hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr) rd hδ hc hw hc₀

/-- **The facts of the frame parts from the copy cuts, the position laws of the pieces and the laws of the turned
pair actions at head cuts refined by the turned action of the centre** (Section 15), the
supports of the pieces given (`rnatBentPieceSupports`). -/
theorem rnatBentFrameRest_of_producersZ (hcut : RNatBentCopyCuts) (hpl : RNatBentPiecePosLaws)
    (hturn : RNatBentTurnedLawsZ) : RNatBentFrameRest :=
  rnatBentFrameRest_of_partsZ @hcut (rnatBentPiecePositions_of_parts @rnatBentPieceSupports @hpl) @hturn

end SymPlGH.Evaluation.Odd.Record
