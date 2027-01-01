module

public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFactorPiecesLeftCarried
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersSlotsMates
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartTwo
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPieceCentreReading
public import SymPlGH.Evaluation.Odd.Record.HeadCutsCentreRefined
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCutsTurnedComm
public import SymPlGH.Evaluation.Odd.Record.OwnCodesDiag
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyActPins
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartSum
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorLeftHJAtMem
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceUWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceUUnitary
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMatePairingSelf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor of a slot piece cut by a member (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

At a member `e` below the corner, with the type of the piece at `e`,
the conjugate by the piece of its pinned comparison-code factor cut by `e` commutes with the chart of the whole turned
left action of the vacuum of that type (`rnatBentJCopyFactorLeftHJMem`, from `rnatBentJCopyFactorLeftHJMem_piece`).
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
  Notation.KJ_BJJ Notation.SJc_HJc Notation.dCell Notation.SLc_eWc Notation.BJc Notation.XJ1_WsJ Notation.ZcJ
  Notation.HostYc_AZJ Notation.PremCX_vWJX Notation.FsJX_PsJX_etc Notation.ZcJX

set_option maxHeartbeats 1600000 in
/-- **The pinned comparison-code factor of a slot piece commutes with the whole turned left action**
(Lemmas 13.19 and 15.17): the first conjunct of the left factor laws. -/
def RNatBentJCopyFactorLeftHJMem : Prop :=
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
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (e : (RbJ).Reg → (IbJ).L.K)
    (he : Mb c₀ e) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
      (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ) →
    ∀ (jL jR jJ jZ : Cd.PlaceQ) (_ : jL = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 0)
      (_ : jR = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 1)
      (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
      (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
      (yJ : HJc → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
      (yZ : ZPJ → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
      (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
      (hwZ : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostYc).obj)
      (_ : ρZ = fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j),
      (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ t : (oneSlotPt S × HJc) × ZPJ,
        (aYJ t.1.1.1 * bYJ t.1.1.2 * ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.1.2))).map X.L.complexEmbedding *
          ZJ t.2) ⊗ₖ (SLc false t.1.1.1 * SLc true t.1.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
            (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc →
      ChartCommL (wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
          ((PremC).Fl.side dWJ (base := baseWJ) a)))
        ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1))
        (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
        (pieceConj (B.data.pieceU a) (XJ1))) (BIX)

set_option maxHeartbeats 1600000 in
/-- **The pinned comparison-code factor of a slot piece commutes with the whole turned left action**
(Lemmas 13.19, 15.16 and 15.17): the matrix of the piece is the coordinate matrix of the
reading of its fused letter on the wire word, unitary, on the side `true`. -/
theorem rnatBentJCopyFactorLeftHJMemI :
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
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (e : (RbJ).Reg → (IbJ).L.K)
    (he : Mb c₀ e) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) e (rdWJ a) ≠ 0 →
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
      (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ) →
    ∀ (jL jR jJ jZ : Cd.PlaceQ) (_ : jL = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 0)
      (_ : jR = RNatCell.cellPlace cell (NC) R' X (EJ) (gJ) 1)
      (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
      (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
      (yJ : HJc → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
      (yZ : ZPJ → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
      (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
      (hwZ : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostYc).obj)
      (_ : ρZ = fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j),
      (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ t : (oneSlotPt S × HJc) × ZPJ,
        (aYJ t.1.1.1 * bYJ t.1.1.2 * ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.1.2))).map X.L.complexEmbedding *
          ZJ t.2) ⊗ₖ (SLc false t.1.1.1 * SLc true t.1.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
            (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc →
      ChartCommL (wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
          ((PremC).Fl.side dWJ (base := baseWJ) a)))
        ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1))
        (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
        (pieceConj (B.data.pieceU a) (XJ1))) (BIX)
  := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ Mb hMb hVac vsel hpiece hvsel c₀
    hc0 hζ e he a ha sp hp hpl jL jR jJ jZ hjL hjR yL hyL yR hyR yJ hyJ yZ hyZ ρZ hwZ hρZ hrd
  kernel_exact rnatBentJCopyFactorLeftHJMem_piece C hs finite roots pair S cell Lc L J hLc hNc hper Hz hLz R' X hmem
    H HL LR hHA hcnt hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ Mb hMb hVac vsel
    hpiece hvsel c₀ hc0 hζ e he a sp hp jL jR jJ hjL hjR yL hyL yR hyR yJ hyJ (by kernel_exact ((BIX).data.pieceU a))
    (by kernel_exact (RNatCell.CellBentData.side_eq_true (BIX).data a))
    (by kernel_exact ((BIX).data.pairWord_side_eq a)) (by kernel_exact ((BIX).data.pieceU_eq_wirePieceU a))
    (by kernel_exact (BIX).data.hUL) (by kernel_exact ((BIX).data.pieceU_unitary a))
    (by kernel_exact ((BIX).data.pieceU_isometry a))

set_option maxHeartbeats 1600000 in
/-- **The pinned comparison-code factor of a slot piece commutes with the whole turned left action**
(Lemmas 13.19, 15.16 and 15.17): the matrix of the piece is the coordinate matrix of the
reading of its fused letter on the wire word, unitary, on the side `true`. -/
theorem rnatBentJCopyFactorLeftHJMem : RNatBentJCopyFactorLeftHJMem := by
  kernel_exact @rnatBentJCopyFactorLeftHJMemI

end SymPlGH.Evaluation.Odd.Record
