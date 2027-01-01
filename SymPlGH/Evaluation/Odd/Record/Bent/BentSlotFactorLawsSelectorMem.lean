module

public import SymPlGH.Util.InstantiatedTerm
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotFactorLawsLeftHJOfMem
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyField
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSandwichPlacesOfMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersMemCell
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartSelector
public import SymPlGH.Evaluation.Odd.Record.SelectorPair
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.SelectorMemTactics

/-!
# The selector form of the factor laws of the slot pieces at a member (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

At a member `e` below the
corner, with the type of the piece at `e` and the pinned comparison-code factor cut by `e`, the centre acting on that
factor as a left multiplier carried through the host gives the commutation of the cut reader slot pieces with the
whole turned left action at the member (`rnatBentSlotsCommLeftOwnMem_of_factorLawsHJSMem`,
`rnatBentSlotFactorLawsLeftHJSMem_of`).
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
/-- **The selector form of the factor laws of the slot pieces** (Lemma 15.17): for every
reading of a live slot piece on left-pinned factors, the conjugate by the piece of its pinned comparison-code factor
commutes with the chart of the whole turned left action of the vacuum of its type, and the uncut centre chart acts on
that factor as a left multiplier `A ⊗ 1` whose extension to the ambient word commutes with the chart. -/
def RNatBentSlotFactorLawsLeftHJSMem : Prop :=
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
    (hD : ∃ (hper' : 2 < 2 ^ s) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
      (Hz' : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
      (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
      (∀ j, cell.SortBridged (comp j) hper') ∧ Lc = cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd ∧
        ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ X.L.complexEmbedding.range)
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
        (pieceConj (B.data.pieceU a) (∑ t : oneSlotPt S × HJc,
          ((aYJ t.1.1 * bYJ t.1.2) * ((RbJ).leftMulC e *
            ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.2))).map X.L.complexEmbedding)) ⊗ₖ
          (SLc false t.1.1 * SLc true t.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.2).submatrix
              eWc eWc)) ∧
      ∃ A : Matrix (RbJ).Reg (RbJ).Reg ℂ,
        XJ1 * (∑ z : ZPJ, ZJ z ⊗ₖ ((placeSlice (Y := WsJ) (ρZ sp.1) z)ᴴ).submatrix eWc eWc) =
          (A ⊗ₖ (1 : Matrix _ _ ℂ)) * XJ1 ∧
        ChartCommL (wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
          ((PremC).Fl.side dWJ (base := baseWJ) a)))
        ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1))
        (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (A ⊗ₖ (1 : Matrix _ _ ℂ))) (BIX)

set_option maxHeartbeats 1600000 in
/-- **The centre acts on the pinned factor of a slot piece as a left multiplier** (Lemma 15.17): the uncut
centre chart `Σ_z R(1 y_Z(z)) ⊗ ρ^Z_z†′` times the pinned comparison-code factor is `(A ⊗ 1)` times that factor, for a
left multiplier `A` in the complex span of the left multiplications of the reference, carried through unchanged by
the passage of the host. -/
def RNatBentCentreSelectorLeftHJMem : Prop :=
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
    (hD : ∃ (hper' : 2 < 2 ^ s) (Hg : RNatCell.CellLetterData cell cell.gradeWordCode cell.gradeLetterPasses)
      (Hz' : RNatCell.CentreLetterData cell) (comp : Fin 2 → RNatCell.CellSortCode cell) (kc : Fin 2 → ℕ)
      (Dd : ∀ j, RNatCell.CellDiagData cell (comp j).K (comp j).Pw (kc j)),
      (∀ j, cell.SortBridged (comp j) hper') ∧ Lc = cell.sortsLeftD hper' (cell.cellSorts Hg Hz' comp) kc Dd ∧
        ∀ z ∈ RNatCell.diagEntries Cd (cell.cellSorts Hg Hz' comp) kc Dd, z ∈ X.L.complexEmbedding.range)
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
      ∃ A : Matrix (RbJ).Reg (RbJ).Reg ℂ, A ∈ Submodule.span ℂ (Set.range (RbJ).leftMulC) ∧
        XJ1 * (∑ z : ZPJ, ZJ z ⊗ₖ ((placeSlice (Y := WsJ) (ρZ sp.1) z)ᴴ).submatrix eWc eWc) =
          (A ⊗ₖ (1 : Matrix _ _ ℂ)) * XJ1 ∧
        rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) A =
          A ⊗ₖ (1 : Matrix _ _ ℂ)) (BIX)

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 12000 in
/-- **The commutation of the slot pieces with the whole turned left action from the selector form of the factor laws**
(Lemmas 13.19, 15.16 and 15.17). -/
theorem rnatBentSlotsCommLeftOwnMem_of_factorLawsHJSMem (hsp : RNatBentSandwichPlacesLeftMem)
    (hF : RNatBentSlotFactorLawsLeftHJSMem) :
    RNatBentSlotsCommLeftOwnMem := by
  intro q P Rp D s C hs finite roots pair i₁ i₂ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt
    hHZ hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hw hc₀ Mb hMb hVac vsel hpiece
    hvsel c₀ hc0 hζ e he a ha hsl
  bix_def Barg
  let sp := Exists.choose hsl
  have hxsp := Exists.choose_spec hsl
  have hp := hxsp
  have hpl := (law_at% hsp [q, P, Rp, D, s, C, hs, finite, roots, pair, i₁, i₂, S, cell, Lc, L, J, hLc, hNc, hper,
    Hz, hLz, Cd, k', R', X, hmem, H, HL, LR, hHA, hcnt, hK, hO, hR, hE, hav, hsupp, hN, hNe, hNm, hNu, hZ, hcore,
      hNB, hNC, hnat, Rr, rd, hδ, hc, hw, hc₀, Mb, hMb, hVac, vsel, hpiece, hvsel, c₀, hc0, hζ, e, he, a, ha, sp, hp])
  have hsl := RNatCell.slotPiece_lt_readerCount_of_reading hζ sp
  have hcen : (RbJ).IsCentral e := hMb.central c₀ e he
  have hg : ∀ s' x, MatOverL X.L (Cd.gmat s' x) := fun s' x => RNatCell.centreEntries_gmat hE s' x
  have hwZ : ((cellCodes cell Lc) RNatSort.centre).word = RNatCell.keptWord cell (HostYc).obj := by
    kernel_exact congrArg (fun x : LeftOpenedCode S => (x.toOpenedCode cell.M cell.conj cell.keep cell.xfer).word) hLz
  have hCR := hHZ hwZ
  have hcommA := hHZc hwZ
  have hc3 := hCR.2.2.2 sp.1 (H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).2
  let iL := Exists.choose hc3
  have hxiL := Exists.choose_spec hc3
  let iR := Exists.choose hxiL
  have hxiR := Exists.choose_spec hxiL
  let xz := Exists.choose hxiR
  have hxxz := Exists.choose_spec hxiR
  have hcut := hxxz
  have hpl' := hpl (kcast% (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j)) (kcast% iL)
    (kcast% iR) (kcast% xz) (kcast% hcut)
  have hposL := hpl'.1
  have hposR := hpl'.2
  let gUse := place_move% hposL
  have key := RNatCell.HeadsAtOpened.slotPiece_pinned_reading_at (cell := cell) (H := H) (HL := HL) (LR := LR) hR hg
    a sp hp hsl (ResolvedChargedData.srtJ (L := L) sp.1) ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1) (kcast% (Equiv.refl
      (HJc)))
    (fun _ _ => by kernel_refl) gUse (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j) iL
      iR xz (kcast% hcut)
    (kcast% (hCR.2.2.1 sp.1 iL iR xz)) (kcast% (hcommA sp.1 xz iL iR ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)))
      (kcast% hposL) (kcast% hposR)
  let yL := Exists.choose key
  have hxyL := Exists.choose_spec key
  let hyL := Exists.choose hxyL
  have hxhyL := Exists.choose_spec hxyL
  let yR := Exists.choose hxhyL
  have hxyR := Exists.choose_spec hxhyL
  let hyR := Exists.choose hxyR
  have hxhyR := Exists.choose_spec hxyR
  let yJ := Exists.choose hxhyR
  have hxyJ := Exists.choose_spec hxhyR
  let hyJ := Exists.choose hxyJ
  have hxhyJ := Exists.choose_spec hxyJ
  let yZ := Exists.choose hxhyJ
  have hxyZ := Exists.choose_spec hxhyJ
  let hyZ := Exists.choose hxyZ
  have hxhyZ := Exists.choose_spec hxyZ
  have hrd := hxhyZ.1
  have hFl := (law_at% hF [q, P, Rp, D, s, C, hs, finite, roots, pair, i₁, i₂, S, cell, Lc, L, J, hLc, hNc, hper, Hz,
    hLz, Cd, k', R', X, hmem, H, HL, LR, hHA, hcnt, hK, hO, hR, hE, hD, hav, hsupp, hN, hNe, hNm, hNu, hZ, hcore,
      hNB, hNC, hnat, Rr, rd, hδ, hc, hw, hc₀, Mb, hMb, hVac, vsel, hpiece, hvsel, c₀, hc0, hζ, e, he, a, ha, sp, hp,
        hpl])
    ⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩ ⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩
    ⟨ResolvedChargedData.srtJ (L := L) sp.1, (Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)⟩
    ⟨Sum.inr RNatSort.centre, (Fintype.equivFin _).symm xz⟩ (kcast% hposL) (kcast% hposR) (kcast% yL)
    (kcast% hyL) (kcast% yR) (kcast% hyR) (kcast% yJ) (kcast% hyJ) (kcast% yZ) (kcast% hyZ)
    (kcast% (fun j => ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) j)) (kcast% hwZ) rfl
    (kcast% hrd)
  have hLA : ∀ s' : oneSlotPt S, (RbJ).leftMulC e * (aYJ s'.1 * bYJ s'.2) =
      (aYJ s'.1 * bYJ s'.2) * (RbJ).leftMulC e := by
    intro s'
    have l : Commute ((RbJ).leftMulC e) (aYJ s'.1) := by
      kernel_exact RecordDatum.leftMulC_comm_rightMul_map (lawsbJ) hcen ((RbJ).prod (RbJ).unit (yL s'.1))
    have r : Commute ((RbJ).leftMulC e) (bYJ s'.2) := by
      kernel_exact RecordDatum.leftMulC_comm_rightMul_map (lawsbJ) hcen ((RbJ).prod (RbJ).unit (yR s'.2))
    kernel_exact (l.mul_right r).eq
  have hfac := leftMul_sum_kron_pinned ((RbJ).leftMulC e) (fun s' : oneSlotPt S => aYJ s'.1 * bYJ s'.2)
    (fun h : HJc => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ h))).map X.L.complexEmbedding) (fun z : ZPJ => ZJ z)
    hLA (fun s' : oneSlotPt S => SLc false s'.1 * SLc true s'.2)
    (fun h : HJc => (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 h)
    (fun z : ZPJ => (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1))
      (ResolvedChargedData.centreHostAction (cellCodes cell Lc) L (AZJ) sp.1) z)ᴴ) eWc
  have hF1 := hFl.1
  have hex := hFl.2
  let A := Exists.choose hex
  have hxA := Exists.choose_spec hex
  have hsel := hxA.1
  have hA := hxA.2
  have hU := (Barg).data.unitValC_pieceφ a
  have hTheta := RecordDatum.obimod_wireSmReader (W := WbJ) (IbJ).laws (hWbJ) a
  finish_member hU, hcen, e, hTheta, hrd, hfac, hsel, hF1, A, hA

set_option maxHeartbeats 1600000 in
/-- **The selector form of the factor laws of the slot pieces** from the pinned comparison-code factor and the centre
acting on it as a left multiplier (Lemmas 15.17 and 15.24). -/
theorem rnatBentSlotFactorLawsLeftHJSMem_of (h1 : RNatBentJCopyFactorLeftHJMem)
    (hS : RNatBentCentreSelectorLeftHJMem) : RNatBentSlotFactorLawsLeftHJSMem := by
  pair_selector_laws h1 hS

end SymPlGH.Evaluation.Odd.Record
