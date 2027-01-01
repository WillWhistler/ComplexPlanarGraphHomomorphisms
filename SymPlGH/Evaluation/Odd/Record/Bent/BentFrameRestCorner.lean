module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameWiringParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent

/-!
# The laws of the turned pair actions at the corners and the facts of the frame parts (Lemmas 15.17, 15.19 and 15.24)

Lemmas 15.17, 15.19 and 15.24.

The laws of the turned pair actions of the host of the type of each piece live at a corner, with the cut reader
carried to the pair, after the cut by the incidence of the corner type (`RNatBentTurnedLaws`), at the types of the
pieces at the corners read as `1`. With the copy cut data of the copies of the centre and the positions of the points
they give the facts of the frame parts (`rnatBentFrameRest_of_parts`), and with the inputs of the projection rule
and the double crossing of the uncut host the data of the host of the cell (`rnatBentCellData_of_parts`).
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
  Notation.hFC Notation.IbZ_WbZ Notation.RbZ Notation.PremC

with_proofs_inline
/-- **The laws of the turned pair actions at every corner at the cell's own codes** (Lemma 15.17):
in the setting of `RNatBentFrameRest`, for every choice of the facts of the copies of the centre, of the
types of the selected pieces, of a projection rule on the wire letters and of realized copies of the centre, at the
premises of the host of the cell (`RNatCell.BentCellPremises.TurnedLaws`). -/
def RNatBentTurnedLaws : Prop :=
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
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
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
  B.data.turnedLawsAt rd hδ hsupp (B.data.readers rd hδ hsupp hw)
      (B.data.physVacua rd hδ hav hsupp hc₀) hc hpiece) (BIX)

/-- **The positions and carriers at every corner of the premises of inputs of the host of the cell from the positions
of the points and the laws of the turned pair actions** (Section 15): for any inputs `B` of the
host of the cell, the types of the selected pieces from the positions of the points
(`CellBentData.pieceTypes_of_positions`), read at the premises (`CellBentData.premises_pieceTypes`), and the positions
and carriers from the laws of the turned pair actions there (`BentCellPremises.cornerParts_of_turnedLaws`). -/
theorem cornerParts_of_positions_turnedLaws {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} {C : FramedCyclicPresentation D (2 ^ s)} {finite : C.HasFiniteRawType}
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))} [Nonempty pair.rightSupport]
    [Nonempty pair.leftSupport] {S : ChargedSupportInputs D (2 ^ s) pair} {cell : RNatCell S C finite}
    {Lc : RNatSort → LeftOpenedCode S} {L : CrossLaws (cellCodes cell Lc)}
    {J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L} {Cd : (NC).family.Coords} {k' : ℕ}
    {R' : Cd.FrameResolution k'}
    {X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
      (pointReaders R'.toSlotFrame ((NC).points R') ((NC).readers R'))}
    {hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ (J R').1.toOpenedCompReaders j i p q ∈ X.L.complexEmbedding.range}
    {H : (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).HeadCuts}
    {HL : H.Legs} {LR : H.LegReads HL}
    {hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K}
    {hO : MatOverL X.L cell.O.res.ι}
    {hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      (((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h}
    {hsupp : X.SupportRecord pair}
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO) (hpos : B.data.PiecePositions)
    (hturn : ∀ (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
      (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
      (hc : FusedSlotCountsAt B.data.dB X (EbC)) (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
      B.data.turnedLawsAt rd hδ hsupp (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀) hc
        hpiece)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EbC).rs j).w.get t) ((EbC).img j t))
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))) :
    (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
      hc).CornerParts :=
  RNatCell.BentCellPremises.cornerParts_of_turnedLaws _
    (RNatCell.CellBentData.premises_pieceTypes rd hδ _ hsupp _ _ hc
      (RNatCell.CellBentData.pieceTypes_of_positions _ hpos))
    (hturn rd hδ hc (RNatCell.CellBentData.pieceTypes_of_positions _ hpos) hw hc₀)

/-- **The facts of the frame parts at the cell's own codes from their parts** (Section 15): the
facts of the copies of the centre from their copy cut data, the types of the selected pieces
from the positions of the points, and the positions and carriers at every corner from the laws of the turned pair
actions. -/
theorem rnatBentFrameRest_of_parts (hcut : RNatBentCopyCuts) (hpos : RNatBentPiecePositions)
    (hturn : RNatBentTurnedLaws) : RNatBentFrameRest := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hHZ _
    hK hO hR hE _ hav hsupp
    hN hNe hNm hNu hZ hcore hNB hNC hnat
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
      H HL LR hHA hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr) rd hδ hc hw hc₀

/-- **The laws of the turned pair actions at the class corners at the cell's own codes**
(Lemmas 15.17 and 15.24): as `RNatBentTurnedLaws`, for every relation of class corners with the member laws and types
of the pieces at the class corners (`RNatCell.BentCellPremises.TurnedLawsMem`). -/
def RNatBentTurnedLawsMem : Prop :=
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
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K)
    (hO : MatOverL X.L cell.O.res.ι)
    (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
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
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i)))
    (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop)
    (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (_ : RNatCell.MemberLaws R' X (EbC) Mb) (hpiece : (PremC).PieceTypesMem Mb vsel),
  (PremC).TurnedLawsMem Mb vsel hpiece) (BIX)

/-- **The class corners of the premises of the host of the cell at the cell's own codes**
(Lemmas 15.17 and 15.24): in the setting of `RNatBentFrameRest`, a relation of class corners below the corners with
the member laws and types of the pieces at them, passing the vacua, the readers and their mates, closed, covering the
top labels and orthogonal. -/
def RNatBentClassLaws : Prop :=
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
    (_hD : cell.OwnDiagIn Lc Cd X.L)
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
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∃ (Mb : ((RbZ).Reg → (IbZ).L.K) → ((RbZ).Reg → (IbZ).L.K) → Prop)
    (vsel : ((RbZ).Reg → (IbZ).L.K) → Fin (IbZ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (_ : RNatCell.MemberLaws R' X (EbC) Mb) (_ : (PremC).PieceTypesMem Mb vsel),
    (PremC).MemberVacua Mb ∧ (PremC).ClassMates Mb ∧ (PremC).ClassReaders Mb ∧ (PremC).ClassClosed Mb ∧
      (PremC).MemberCover Mb ∧ (PremC).MemberCoverRoot Mb ∧ (PremC).ClassOrth Mb ∧ (PremC).ClassScalar Mb ∧
      ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbZ) e (RecordDatum.wireSmReader (WbZ) (IbZ).laws a) ≠ 0 →
        vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a) (BIX)

end SymPlGH.Evaluation.Odd.Record
