module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentSandwichPlacesOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFactorPiecesLeftCarriedMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The places of the sandwiched factors at every live slot piece at the members below a corner (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

At a piece live at a member `e` the corner type is the type of the piece at `e` (`cornerTy_live`), whose vacuum is
`vsel e a` (`BentCellPremises.pieceTyMem_spec`), the place pair `vSel` of the cut of the piece (the law `hvsel`). The
member is central (`RNatCell.MemberLaws`), so the old places of every decomposition of its head cut are at the twisted
pins of the shift of the vacuum of its type (`RNatCell.HeadsAtOpened.sandwichPlaces_vSel`):
`rnatBentSandwichPlacesLeftMem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs Kronecker

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.OrderedCoordinateMatrix

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC Notation.PremC
  Notation.EJ Notation.IbJ_WbJ_etc Notation.tyKJ_hhJ_etc Notation.vWJ Notation.wTJ_wFJ_etc Notation.hvJ_evC_etc
  Notation.aYJ_bYJ_etc Notation.EDagY_YB_etc Notation.RngY_WAY_etc Notation.ExtCY Notation.CBaseY_EActY
  RNatCell.Notation.cw Notation.PosEY Notation.PckJ_2 Notation.AFJ_AJo_etc Notation.HW8J Notation.CP8J_PinJ Notation.BZJ
  Notation.KJ_BJJ Notation.SJc_HJc Notation.dCell Notation.SLc_eWc Notation.BJc Notation.PremCX_vWJX
  Notation.FsJX_PsJX_etc

set_option maxHeartbeats 1600000 in
/-- **The places of the sandwiched factors at every slot piece live at a member**
(Lemmas 15.17 and 15.24): the vacuum of
the corner type of a piece live at a member is its place pair `vSel`, at which its old places sit at
the twisted pins. -/
theorem rnatBentSandwichPlacesLeftMemI :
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
    (Mb : ((RbJ).Reg → (IbJ).L.K) → ((RbJ).Reg → (IbJ).L.K) → Prop) (hMb : RNatCell.MemberLaws R' X (EJ) Mb)
    (hVac : ∀ c₀ e, Mb c₀ e → ∀ v, RecordDatum.ocut (RbJ) e ((PremC).Cw.vacua.e v) =
      RecordDatum.rcut (lawsbJ) e ((PremC).Cw.vacua.e v))
    (vsel : ((RbJ).Reg → (IbJ).L.K) → Fin (IbJ).datum.slotMatePieces → (PremC).Cw.vacua.V)
    (hpiece : (PremC).PieceTypesMem Mb vsel)
    (hvsel : ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
      vsel e a = RNatCell.HeadsAtOpened.vSel cell H HL LR e a),
  ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
      (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (e : (RbJ).Reg → (IbJ).L.K) (he : Mb c₀ e)
    (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
      (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ)) (BIX)
  := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hOwn hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ Mb hMb hVac vsel hpiece hvsel c₀ hc0
    hζ e he a ha sp hp
  have h₁ := RecordDatum.RecordVacua.cornerTy_live (X := (PremCX).Cw.vacua) (rd := rdWJ) (c := e)
    (ty := (PremCX).pieceTyMem Mb vsel hpiece hc0 hζ he) (t := (PremCX).cornerType hc0) (a := a) ha
  have hv := (congrArg (fun t => t.1) h₁).trans
    (((PremCX).pieceTyMem_spec Mb vsel hpiece hc0 hζ he ha).1.trans (hvsel c₀ e he a ha))
  have key := RNatCell.HeadsAtOpened.sandwichPlaces_vSel hHA e (hMb.central c₀ e he) a sp hp
    (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) ha
  kernel_exact (Eq.mpr (congrArg (fun v => RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL)
    (LR := LR) a sp (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp)
    ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift v)) hv) key)

set_option maxHeartbeats 1600000 in
/-- **The places of the sandwiched factors at every slot piece live at a member**
(Lemmas 15.17 and 15.24): the vacuum of
the corner type of a piece live at a member is its place pair `vSel`, at which its old places sit at
the twisted pins. -/
theorem rnatBentSandwichPlacesLeftMem : RNatBentSandwichPlacesLeftMem := by
  kernel_exact @rnatBentSandwichPlacesLeftMemI

end SymPlGH.Evaluation.Odd.Record
