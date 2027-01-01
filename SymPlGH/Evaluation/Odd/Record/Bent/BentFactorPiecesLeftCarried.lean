module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFactorPiecesLeftCarriedChart
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersPinData
public import SymPlGH.Evaluation.Odd.Record.PinWitnessCarryGuard
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWholeLactPinsAt
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pinned data of the left reader laws at the slot pieces from the carried charts (Lemmas 13.19, 15.16 and 15.17)

Lemmas 15.16 and 15.17 (an old passage can move the
points, and the transported index is used at the far end of a passage), Lemma 13.19.

The chart of a live slot piece on right-pinned factors `A_x F_t` with the pins carried by `d`
(`RNatBentPieceChartsLeftCarriedParts`), the places of the sandwiched factors at every live slot piece
(`RNatBentSandwichPlacesLeft`) and the pinwise law with the carried coefficients
(`RNatBentPieceLawLeftCarried`, `Σ_(s, z) d(s, z, x, r) P_s (Σ_y M(z, y) K(y₁, r) ⊗ σ_y)′ = σ_(r, x) P_r` beside
each factor `A_x F_r`) give the pinned data of the left reader laws at the slot pieces
(`rnatBentPinDataLeftSlots_of_carried`): the factors move through the host word by the moves of the images and the
blocks of the cell pin passage, the whole turned left action is read on the pins (`rnatBentWholeLactPins`), and no
sandwich between distinct pins has to vanish
(`pin_cross_carry`, `moves_carry`, `weighted_law_carry_guard`).
-/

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

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.hFC Notation.EJ
  Notation.IbJ_WbJ_etc Notation.wTJ_wFJ_etc Notation.aYJ_bYJ_etc Notation.EDagY_YB_etc Notation.RngY_WAY_etc
  Notation.ExtCY Notation.CBaseY_EActY RNatCell.Notation.cw Notation.PosEY Notation.AFJ Notation.HW8J Notation.CP8J_PinJ
  Notation.AJo Notation.SJc_HJc

set_option hygiene false in
local notation "mulRJ" A:max B:max => (HMul.hMul (α := Matrix (RbJ).Reg (RbJ).Reg ℂ) (β := Matrix (RbJ).Reg (RbJ).Reg ℂ)
  (γ := Matrix (RbJ).Reg (RbJ).Reg ℂ) A B)

set_option hygiene false in
local notation "AJp" x:max => (typed% (Matrix (RbJ).Reg (RbJ).Reg ℂ)
  (((RbJ).rightMul ((RbJ).prod c₀ (yJ x.1))).map X.L.complexEmbedding * ZJ x.2))

open scoped Notation.dCell Notation.SLc_eWc Notation.hPC_tyKJ Notation.PremC Notation.vWJ

set_option hygiene false in
local notation "LtJ" => (List (Fin (RbJ).letters))

set_option hygiene false in
local notation "hvJ" => (typed% (@Eq (LtJ) (vWJ a) (typed% (LtJ) (RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))))
  (congrArg (fun b => [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b])
    (RNatCell.CellBentData.side_eq_true B.data a)))

set_option hygiene false in
local notation "hhJ" => (typed% (@Eq (LtJ) ((PremC).Cw.vacua.host (tyKJ).1) (typed% (LtJ) (RNatCell.cellWord cell (NC)
  R' X (EJ) (HBJ)))) (PremC).hH)

set_option hygiene false in
local notation "huJ" => (typed% (@Eq (LtJ) ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)
    (typed% (LtJ) (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))))
  (congrArg₂ (· ++ ·) (PremC).hH (congrArg (fun b => [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b])
    (RNatCell.CellBentData.side_eq_true B.data a))))

set_option hygiene false in
local notation "cvJ" => (typed% (WordIdx (RbJ).letterDim (vWJ a) = WordIdx (RnC).letterDim (RNatCell.cellWord cell
  (NC) R' X (EJ) (wTJ ⊗ wFJ)))
  (congrArg (WordIdx (RbJ).letterDim) (hvJ)))

set_option hygiene false in
local notation "chJ" => (typed% (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) =
    WordIdx (RnC).letterDim (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ)))
  (congrArg (WordIdx (RbJ).letterDim) (hhJ)))

set_option hygiene false in
local notation "cuJ" => (typed% (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a) =
    WordIdx (RnC).letterDim (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ))))
  (congrArg (WordIdx (RbJ).letterDim) (huJ)))

open scoped Notation.gJ

set_option hygiene false in
local notation "evC" => (Equiv.cast (cvJ)).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))

set_option hygiene false in
local notation "ehC" => (Equiv.cast (chJ)).trans
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ))

open scoped Notation.PckJ

set_option hygiene false in
local notation "FsJ" s:max => (typed% (Matrix (RbJ).Reg (RbJ).Reg ℂ) (rightMulM
  (typed% (Matrix (RbJ).Reg ((RbJ).Reg × (RbJ).Reg) ℂ) (Cd.compMul R'.ι))
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())))

set_option hygiene false in
local notation "PsJ" s:max => (typed% (Matrix (WordIdx (RbJ).letterDim (vWJ a))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)) ℂ)
  (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
    RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC))) (s, z) (s, y)).submatrix
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
    (Equiv.cast (cvJ))
    (Equiv.cast (cuJ))))

set_option hygiene false in
local notation "GcJ" p:max y:max =>
  (∑ k, (show Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ from
    ∑ w, wt k w • (LfB (RNatCell.cellPairPt S) p * MidS p w).submatrix (evC) (evC)) * Rt k y)

set_option hygiene false in
local notation "hhwJ" => (typed% ((PremC).Cw.vacua.host (tyKJ).1 = HW8J)
  ((PremC).hH.trans (RNatCell.fusedBend_hostWord_pairs (X := X) (E := EJ))))

set_option hygiene false in
local notation "mulHJ" A:max B:max => (HMul.hMul
  (α := Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
  (β := Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
  (γ := Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ) A B)

set_option hygiene false in
local notation "cwJ" => (typed% (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) =
    WordIdx (X.bendWireDatum (EJ) false).letterDim (HW8J))
  (congrArg (WordIdx (RbJ).letterDim) (PremC).hH))

set_option hygiene false in
local notation "BZJ" c':max c:max =>
  (typed% (Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
  ((ResolvedChargedData.hostPairMoves R' X (EJ) (Sum.inr RNatSort.centre) c' c).submatrix
    (Equiv.cast (cwJ)) (Equiv.cast (cwJ))))

set_option hygiene false in
local notation "KJ" t:max p:max =>
  (typed% (Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
    ((passageBlock (RNatCell.cellPairPassMat cell (HBJ)) t p).submatrix (ehC) (ehC)))

set_option hygiene false in
local notation "BJJ" k:max h:max =>
  (typed% (Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
  ((ResolvedChargedData.hostPairMoves R' X (EJ) sJ k h).submatrix
    (Equiv.cast (cwJ)) (Equiv.cast (cwJ))))

set_option hygiene false in
local notation "FsJs" s:max => (typed% (Matrix (RbJ).Reg (RbJ).Reg ℂ) (rightMulM
  (typed% (Matrix (RbJ).Reg ((RbJ).Reg × (RbJ).Reg) ℂ) (Cd.compMul R'.ι))
  (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map X.L.complexEmbedding *ᵥ
    fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
      pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ())))

set_option hygiene false in
local notation "BJc" k:max h:max =>
  (typed% (Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) ℂ)
  ((ResolvedChargedData.hostPairMoves R' X (EJ) (SJc) k h).submatrix
    (Equiv.cast (cwJ)) (Equiv.cast (cwJ))))

set_option hygiene false in
local notation "PsK" s:max => (typed% (Matrix (WordIdx (RbJ).letterDim (vWJ a))
    (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)) ℂ)
  (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
    RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC))) (s, z) (s, y)).submatrix
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
  (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hv))
    (Equiv.cast (congrArg (WordIdx (RbJ).letterDim) hu))))

with_proofs_inline
set_option maxHeartbeats 6000000 in
/-- **At inputs `B` of the host of the cell: The places of the sandwiched factors at every live slot
piece** (Lemma 15.17):
the premise `RNatCell.HeadsAtOpened.SandwichPlaces` of `RNatBentPieceChartsLeftCarriedParts` at every corner and live
slot piece. -/
def RNatBentSandwichPlacesLeftAt
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO) : Prop :=
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hpiece : B.data.PieceTypes)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
      (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
      (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ)

/-- **The places of the sandwiched factors at every live slot piece** (Lemma 15.17): the premise
`RNatCell.HeadsAtOpened.SandwichPlaces` of `RNatBentPieceChartsLeftCarriedParts` at every corner and live slot piece. -/
prop_def RNatBentSandwichPlacesLeft : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
      [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
      (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
      (hNc : RNatCodes cell (NpC))
      (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    @RNatBentSandwichPlacesLeftAt q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R'
      X hmem H HL LR hHA _hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B) (BIX)

with_proofs_inline
set_option maxHeartbeats 6000000 in
/-- **At inputs `B` of the host of the cell: The pinwise law of the carried charts**
(Lemmas 13.19, 15.16 and 15.17): for every chart of a live slot piece on right-pinned factors with
the pins carried by `d` (the data of
`RNatBentPieceChartsLeftCarriedParts`), the pinwise law with the carried coefficients beside the factor `A_x F_r`, `A_x
F_r ⊗ Σ_(s, z) d(s, z, x, r) P_s (Σ_y M_J(z₁, y₁) M_Z(z₂, y₂) K(y_t, r) ⊗ σ_y)′ = A_x F_r ⊗ σ_(r, x) P_r` (nothing is
asked at the factors that vanish). -/
def RNatBentPieceLawLeftCarriedAt
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO) : Prop :=
  ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
    (hpiece : B.data.PieceTypes)
    (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
    (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
      (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
  ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
      (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
    RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
    ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
    RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
      (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ) →
    ∀ (jL jR jJ jZ : Cd.PlaceQ)
      (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
      (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
      (yJ : HJc → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
      (yZ : ZPJ → (RbJ).Reg → X.L.K)
      (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
      (φL : S.outer.X false ≃ S.outer.X (Fine.lastTwo cell.O.sort 0))
      (φR : S.outer.X true ≃ S.outer.X (Fine.lastTwo cell.O.sort 1))
      (_ : ∀ s' : oneSlotPt S, RNatCell.cellPinsEquiv cell s' = (φL s'.1, φR s'.2))
      (_ : ∀ x, aYJ x = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0 (φL x))
      (_ : ∀ y, bYJ y = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1 (φR y))
      (_ : ∀ (s' : oneSlotPt S) (z : HJc × ZPJ),
        mulRJ (FsJs s') (AJp z) = ∑ x, ∑ s'', dCell s' z x s'' • (mulRJ (AJp x) (FsJs s'')))
      (σ : oneSlotPt S × (HJc × ZPJ) →
        Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (_ : wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (HJc × ZPJ), (mulRJ (AJp x.2) (FsJs x.1)) ⊗ₖ σ x)
      (hx : oneSlotPt S × (HJc × ZPJ) → (RbJ).Reg → X.L.K)
      (ρ : oneSlotPt S × (HJc × ZPJ) →
        Matrix (WordIdx (RbJ).letterDim [baseWJ a]) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
      (_ : (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ x, ((RbJ).rightMul (hx x)).map X.L.complexEmbedding ⊗ₖ ρ x)
      (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), mulRJ (AJp x.2) (FsJs x.1) = ((RbJ).rightMul ((RbJ).prod c₀ (hx x))).map
        X.L.complexEmbedding)
      (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), σ x = B.data.pieceU a * ρ x * (B.data.pieceU a)ᴴ)
      (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
      (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), ρ x = ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
        (SLc false t.1.1.1 * SLc true t.1.1.2 *
          (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
          (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc),
      ∀ (x : HJc × ZPJ) (r : oneSlotPt S), (mulRJ (AJp x) (FsJs r)) ⊗ₖ (∑ s' : oneSlotPt S, ∑ z : HJc × ZPJ, dCell s'
        z x r •
        (HMul.hMul (α := Matrix (WordIdx (RbJ).letterDim (vWJ a))
          (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)) ℂ)
          (β := Matrix (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a))
            (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)) ℂ) (PsJ s')
          ((∑ y : oneSlotPt S × (HJc × ZPJ),
          (mulHJ (mulHJ (BJc z.1 y.2.1) (BZJ z.2 y.2.2)) (KJ y.1 r)) ⊗ₖ σ y).submatrix
            (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
            (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))))) =
        (mulRJ (AJp x) (FsJs r)) ⊗ₖ (σ (r, x) * PsJ r)

/-- **The pinwise law of the carried charts** (Lemmas 13.19, 15.16 and 15.17): for every chart of a live slot
piece on right-pinned factors with the pins carried by `d` (the data of `RNatBentPieceChartsLeftCarriedParts`), the
pinwise law with the carried coefficients beside the factor `A_x F_r`,
`A_x F_r ⊗ Σ_(s, z) d(s, z, x, r) P_s (Σ_y M_J(z₁, y₁) M_Z(z₂, y₂) K(y_t, r) ⊗ σ_y)′ = A_x F_r ⊗ σ_(r, x) P_r`
(nothing is asked at the factors that vanish). -/
prop_def RNatBentPieceLawLeftCarried : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
      [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
      (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
      (hNc : RNatCodes cell (NpC))
      (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    @RNatBentPieceLawLeftCarriedAt q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k'
      R' X hmem H HL LR hHA _hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B) (BIX)

/-- **Pins that are products of commuting orthogonal place idempotents, over any matrices** (Lemma 15.17): the pins are
orthogonal idempotents, cross the host as the place pins do, and the products of the images of the comparison code
and of the centre cross the host by the products of their moves. -/
theorem pinsCarried_algebra {ι TL TR U0 U1 HJ Zc η V Wd : Type} [Fintype ι] [DecidableEq ι] [Fintype η]
    [DecidableEq η] [Fintype TL] [DecidableEq TL] [Fintype TR] [DecidableEq TR] [DecidableEq U0] [DecidableEq U1]
    [Fintype HJ] [DecidableEq HJ] [Fintype Zc] [DecidableEq Zc] [Fintype V] [DecidableEq V] [Fintype Wd]
    [DecidableEq Wd]
    (F : TL × TR → Matrix ι ι ℂ) (g0 : U0 → Matrix ι ι ℂ) (g1 : U1 → Matrix ι ι ℂ) (eP : TL × TR ≃ U0 × U1)
    (hT : (∀ s, F s = g0 (eP s).1 * g1 (eP s).2) ∧
      (∀ x x', g0 x * g0 x' = if x = x' then g0 x else 0) ∧
      (∀ y y', g1 y * g1 y' = if y = y' then g1 y else 0) ∧
      (∀ x y, g0 x * g1 y = g1 y * g0 x))
    (φL : TL ≃ U0) (φR : TR ≃ U1) (hφ : ∀ s, eP s = (φL s.1, φR s.2))
    (a : TL → Matrix ι ι ℂ) (b : TR → Matrix ι ι ℂ) (hpL : ∀ x, a x = g0 (φL x)) (hpR : ∀ y, b y = g1 (φR y))
    (W : RefPassage ι η ℂ) (Kp : TL × TR → TL × TR → Matrix η η ℂ)
    (hPin : ∀ t : TL × TR, rightCutMat W (a t.1 * b t.2) = ∑ p : TL × TR, (a p.1 * b p.2) ⊗ₖ Kp t p)
    (Jm : HJ → Matrix ι ι ℂ) (Zm : Zc → Matrix ι ι ℂ) (BJ : HJ → HJ → Matrix η η ℂ) (BZ : Zc → Zc → Matrix η η ℂ)
    (hJ : ∀ h, rightCutMat W (Jm h) = ∑ k, Jm k ⊗ₖ BJ k h)
    (hZ : ∀ c, rightCutMat W (Zm c) = ∑ c', Zm c' ⊗ₖ BZ c' c)
    (d : TL × TR → HJ × Zc → HJ × Zc → TL × TR → ℂ)
    (hc : ∀ (s : TL × TR) (z : HJ × Zc), F s * (Jm z.1 * Zm z.2) = ∑ x, ∑ s', d s z x s' • ((Jm x.1 * Zm x.2) * F s'))
    (P : TL × TR → Matrix V Wd ℂ) (τ : (TL × TR) × (HJ × Zc) → Matrix Wd Wd ℂ)
    (σ : (TL × TR) × (HJ × Zc) → Matrix V V ℂ)
    (h : ∀ (x : HJ × Zc) (r : TL × TR), ((Jm x.1 * Zm x.2) * F r) ⊗ₖ (∑ s, ∑ z, d s z x r • (P s * τ (r, z))) =
      ((Jm x.1 * Zm x.2) * F r) ⊗ₖ (σ (r, x) * P r)) :
    (∀ s r : TL × TR, F s * F r = if s = r then F r else 0) ∧
    (∀ r : TL × TR, rightCutMat W (F r) = ∑ p : TL × TR, F p ⊗ₖ Kp r p) ∧
    (∀ x : HJ × Zc, rightCutMat W (Jm x.1 * Zm x.2) =
      ∑ z : HJ × Zc, (Jm z.1 * Zm z.2) ⊗ₖ (BJ z.1 x.1 * BZ z.2 x.2)) ∧
    (∀ (s : TL × TR) (rz : (TL × TR) × (HJ × Zc)), F s * ((Jm rz.2.1 * Zm rz.2.2) * F rz.1) =
      ∑ rx : (TL × TR) × (HJ × Zc), ∑ s', carryCoeff d s rz rx s' • ((Jm rx.2.1 * Zm rx.2.2) * F rx.1 * F s')) ∧
    (∀ rx : (TL × TR) × (HJ × Zc), rightCutMat W ((Jm rx.2.1 * Zm rx.2.2) * F rx.1) =
      ∑ rz : (TL × TR) × (HJ × Zc), ((Jm rz.2.1 * Zm rz.2.2) * F rz.1) ⊗ₖ
        ((BJ rz.2.1 rx.2.1 * BZ rz.2.2 rx.2.2) * Kp rx.1 rz.1)) ∧
    (∀ (rx : (TL × TR) × (HJ × Zc)) (s' : TL × TR),
      ((Jm rx.2.1 * Zm rx.2.2) * F rx.1 * F s') ⊗ₖ (∑ s, ∑ rz : (TL × TR) × (HJ × Zc), carryCoeff d s rz rx s' •
        (P s * τ rz)) = ((Jm rx.2.1 * Zm rx.2.2) * F rx.1 * F s') ⊗ₖ (σ rx * P s')) := by
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hT
  have hFs : ∀ s : TL × TR, F s = a s.1 * b s.2 := by
    intro s
    simp only [hT1 s, hφ s, hpL, hpR]
  have ha' : ∀ x x', a x * a x' = if x = x' then a x else 0 := by
    intro x x'
    rw [hpL x, hpL x', hT2 (φL x) (φL x')]
    by_cases hx : x = x'
    · subst hx
      simp
    · rw [if_neg (φL.injective.ne hx), if_neg hx]
  have hb' : ∀ y y', b y * b y' = if y = y' then b y else 0 := by
    intro y y'
    rw [hpR y, hpR y', hT3 (φR y) (φR y')]
    by_cases hy : y = y'
    · subst hy
      simp
    · rw [if_neg (φR.injective.ne hy), if_neg hy]
  have hab' : ∀ x y, a x * b y = b y * a x := by
    intro x y
    rw [hpL x, hpR y]
    exact hT4 (φL x) (φR y)
  have horth : ∀ s r : TL × TR, F s * F r = if s = r then F r else 0 := by
    rintro ⟨s1, s2⟩ ⟨r1, r2⟩
    rw [hFs, hFs, Matrix.mul_assoc, ← Matrix.mul_assoc (b s2), ← hab' r1 s2, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ha', hb']
    by_cases h1 : s1 = r1
    · subst h1
      by_cases h2 : s2 = r2
      · subst h2
        simp
      · simp [h2]
    · simp [h1]
  have hρ : ∀ r : TL × TR, rightCutMat W (F r) = ∑ p : TL × TR, F p ⊗ₖ Kp r p := by
    intro r
    rw [hFs r]
    refine (hPin r).trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [hFs p]
  have hB : ∀ x : HJ × Zc, rightCutMat W (Jm x.1 * Zm x.2) =
      ∑ z : HJ × Zc, (Jm z.1 * Zm z.2) ⊗ₖ (BJ z.1 x.1 * BZ z.2 x.2) := by
    intro x
    rw [← rightCutMat_mul_rightCutMat, hJ x.1, hZ x.2, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [← Matrix.mul_kronecker_mul]
  exact ⟨horth, hρ, hB,
    fun s rz => pin_cross_carry (fun x : HJ × Zc => Jm x.1 * Zm x.2) F d hc horth s rz,
    fun rx => moves_carry W (fun x : HJ × Zc => Jm x.1 * Zm x.2) F (fun z x : HJ × Zc => BJ z.1 x.1 * BZ z.2 x.2)
      (fun r'' r' => Kp r' r'') hB hρ rx,
    fun rx s' => weighted_law_carry_guard (fun x : HJ × Zc => Jm x.1 * Zm x.2) F d horth P τ σ h rx s'⟩

set_option maxHeartbeats 8000000 in
set_option linter.unusedVariables false in
/-- The pinned data of the left reader laws at the slot pieces at inputs of the host of the cell, at the reading of
each live slot piece. -/
theorem rnatBentPinDataLeftSlots_of_carried_core
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO)
    (hsp : @RNatBentSandwichPlacesLeftAt q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz
      Cd k' R' X hmem H HL LR hHA _hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B)
    (hlaw : @RNatBentPieceLawLeftCarriedAt q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz
      Cd k' R' X hmem H HL LR hHA _hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B)
    (hparts : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
        (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
      RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
      ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
      RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
        (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ) →
      ∃ (jL jR jJ jZ : Cd.PlaceQ)
        (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
        (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
        (yJ : HJc → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
        (yZ : ZPJ → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
        (φL : S.outer.X false ≃ S.outer.X (Fine.lastTwo cell.O.sort 0))
        (φR : S.outer.X true ≃ S.outer.X (Fine.lastTwo cell.O.sort 1))
        (_ : ∀ s' : oneSlotPt S, RNatCell.cellPinsEquiv cell s' = (φL s'.1, φR s'.2))
        (_ : ∀ x, aYJ x = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0 (φL x))
        (_ : ∀ y, bYJ y = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1 (φR y))
        (_ : ∀ (s' : oneSlotPt S) (z : HJc × ZPJ),
          mulRJ (FsJs s') (AJp z) = ∑ x, ∑ s'', dCell s' z x s'' • (mulRJ (AJp x) (FsJs s'')))
        (σ : oneSlotPt S × (HJc × ZPJ) →
          Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
        (_ : wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (HJc × ZPJ), (mulRJ (AJp x.2) (FsJs x.1)) ⊗ₖ σ x)
        (hx : oneSlotPt S × (HJc × ZPJ) → (RbJ).Reg → X.L.K)
        (ρ : oneSlotPt S × (HJc × ZPJ) →
          Matrix (WordIdx (RbJ).letterDim [baseWJ a]) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
        (_ : (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ x, ((RbJ).rightMul (hx x)).map X.L.complexEmbedding ⊗ₖ ρ x)
        (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), mulRJ (AJp x.2) (FsJs x.1) = ((RbJ).rightMul ((RbJ).prod c₀ (hx x))).map
          X.L.complexEmbedding)
        (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), σ x = B.data.pieceU a * ρ x * (B.data.pieceU a)ᴴ)
        (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ),
        ∀ x : oneSlotPt S × (HJc × ZPJ), ρ x = ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
          (SLc false t.1.1.1 * SLc true t.1.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
            (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc)
    (hwl : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
        (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces)
      (hv : @Eq (LtJ) (vWJ a) (typed% (LtJ) (RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))))
      (hu : @Eq (LtJ) ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)
          (typed% (LtJ) (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ))))),
      wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
          ((PremC).Fl.side dWJ (base := baseWJ) a)) =
        ∑ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι)
            (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map
              X.L.complexEmbedding *ᵥ
              fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
                pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ()) ⊗ₖ
          (typed% (Matrix (WordIdx (RbJ).letterDim (vWJ a))
              (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)) ℂ)
            (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
              RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC)))
                (s, z) (s, y)).submatrix
            (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
            (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
              (Equiv.cast (typed% (WordIdx (RbJ).letterDim (vWJ a) = WordIdx (RnC).letterDim
                (RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))) (congrArg (WordIdx (RbJ).letterDim) hv)))
              (Equiv.cast (typed% (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a) =
                WordIdx (RnC).letterDim (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))) (congrArg
                  (WordIdx (RbJ).letterDim) hu)))))) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
        (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
      RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
      (∃ s : (IbJ).datum.SlotPiece, (IbJ).datum.slotMateEquiv.symm a = Sum.inl s) →
      RecordDatum.PinDataLeft (lawsbJ) (PckJ a) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
        ((PremC).Fl.side dWJ (base := baseWJ) a)) := by
  intro hc hpiece hw hc₀ c₀ hc0 hζ a ha hsl
  take_chain [sp, hp] := hsl
  have hpl := crossApp% (@hsp) @hc @hpiece @hw @hc₀ @c₀ @hc0 @hζ @a @ha @sp @hp
  take_chain [jL, jR, jJ, jZ, yL, hyL, yR, hyR, yJ, hyJ, yZ, hyZ, φL, φR, hφ, hpL, hpR, hcross, σ, hPc, hx, ρ, hrd,
    hAx, hσ, ρZ, hρZ] := crossApp% (@hparts) @hc @hpiece @hw @hc₀ @c₀ @hc0 @hζ @a @ha @sp @hp @hpl
  have hP := crossApp% (@hlaw) @hc @hpiece @hw @hc₀ @c₀ @hc0 @hζ @a @ha @sp @hp @hpl @jL @jR @jJ @jZ @yL @hyL
      @yR @hyR @yJ @hyJ @yZ @hyZ @φL @φR @hφ @hpL @hpR @hcross @σ @hPc @hx @ρ @hrd @hAx @hσ @ρZ @hρZ
  have hv := hvJ
  have hu := kappend% (PremC).hH (congrArg (fun b => [RecordDatum.fusedX (RbJ) dWJ b, RecordDatum.fusedY (RbJ) dWJ b])
    (RNatCell.CellBentData.side_eq_true B.data a))
  have hW := crossApp% (@hwl) @hc @hpiece @hw @hc₀ @c₀ @hc0 @hζ @a @hv @hu
  have hT := crossApp% (RNatCell.cellTwistedPins_placeFactors cell (NC) R' X (EJ)) (gJ)
  have hPin : ∀ t : oneSlotPt S,
      rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) (PinJ t) =
        ∑ p : oneSlotPt S, PinJ p ⊗ₖ KJ t p :=
    fun t => kcast% (ktrans% (X.rightCutMat_host_placePin R' (EJ) (lawsbJ) (Sum.inl false) (Sum.inl true) jL jR
      RecordDatum.letterCentral_unit RecordDatum.letterCentral_unit yL hyL yR hyR (hhwJ) t.1 t.2)
      (Finset.sum_congr (s₁ := Finset.univ) rfl fun (p : oneSlotPt S) _ => congrArg (fun M => PinJ p ⊗ₖ M)
        (RNatCell.hostPairMoves_cast_mul_eq_block cell (cellCodes cell Lc) L R' X (EJ) (HBJ) (hhJ) (hhwJ)
          (RNatCell.wireKept_rword_hostBlocks (Y := cell)) t.1 p.1 t.2 p.2)))
  have hJ : ∀ hh : HJc,
      rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1))
        (((RbJ).rightMul ((RbJ).prod c₀ (yJ hh))).map X.L.complexEmbedding) =
      ∑ k : HJc, ((RbJ).rightMul ((RbJ).prod c₀ (yJ k))).map X.L.complexEmbedding ⊗ₖ BJc k hh := fun hh =>
    kcast% (X.rightCutMat_host_image R' (EJ) (lawsbJ) (SJc) jJ
      (((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
        (Set.range wemb)).letterCentral
        hc0.1) yJ hyJ (hhwJ) hh)
  have hZm : ∀ c : ZPJ, rightCutMat ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1)) (ZJ c) =
      ∑ c' : ZPJ, ZJ c' ⊗ₖ (BZJ c' c) := fun c =>
    kcast% (X.rightCutMat_host_image R' (EJ) (lawsbJ) (Sum.inr RNatSort.centre) jZ RecordDatum.letterCentral_unit yZ
      hyZ (hhwJ) c)
  have hG := crossApp% (@pinsCarried_algebra) (RbJ).Reg (S.outer.X false) (S.outer.X true)
      (S.outer.X (Fine.lastTwo cell.O.sort 0)) (S.outer.X (Fine.lastTwo cell.O.sort 1)) HJc ZPJ
      (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)) (WordIdx (RbJ).letterDim (vWJ a))
      (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a))
      (inferInstance : Fintype (RbJ).Reg) (inferInstance : DecidableEq (RbJ).Reg)
      (inferInstance : Fintype (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1)))
      (inferInstance : Fintype (S.outer.X false)) (inferInstance : DecidableEq (S.outer.X false))
      (inferInstance : Fintype (S.outer.X true)) (inferInstance : DecidableEq (S.outer.X true))
      (inferInstance : DecidableEq (S.outer.X (Fine.lastTwo cell.O.sort 0)))
      (inferInstance : DecidableEq (S.outer.X (Fine.lastTwo cell.O.sort 1)))
      (inferInstance : Fintype HJc) (inferInstance : DecidableEq HJc) (inferInstance : Fintype ZPJ)
      (inferInstance : DecidableEq ZPJ) (inferInstance : Fintype (WordIdx (RbJ).letterDim (vWJ a)))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim (vWJ a)))
      (inferInstance : Fintype (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)))
      (inferInstance : DecidableEq (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)))
      (fun s' : oneSlotPt S => FsJ s') (RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0)
      (RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1) (RNatCell.cellPinsEquiv cell) hT φL φR hφ
      (fun x => aYJ x) (fun y => bYJ y) hpL hpR ((RbJ).wordPassC (lawsbJ) ((PremC).Cw.vacua.host (tyKJ).1))
      (fun t p : oneSlotPt S => KJ t p) hPin
      (fun hh : HJc => ((RbJ).rightMul ((RbJ).prod c₀ (yJ hh))).map X.L.complexEmbedding) (fun z : ZPJ => ZJ z)
      (fun k hh : HJc => BJc k hh) (fun c' c : ZPJ => BZJ c' c) hJ hZm dCell hcross (fun s' : oneSlotPt S => PsK s')
      (fun rz : oneSlotPt S × (HJc × ZPJ) => Matrix.submatrix (∑ y : oneSlotPt S × (HJc × ZPJ),
        (mulHJ (mulHJ (BJc rz.2.1 y.2.1) (BZJ rz.2.2 y.2.2)) (KJ y.1 rz.1)) ⊗ₖ σ y)
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))
          (appendEquiv (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1) (vWJ a))) σ hP
  exact kex% (oneSlotPt S × (HJc × ZPJ)) (oneSlotPt S) inferInstance inferInstance
    (fun y : oneSlotPt S × (HJc × ZPJ) => AJp y.2 * FsJs y.1) σ (fun s' : oneSlotPt S => FsJs s') (carryCoeff dCell)
    hPc hG.2.2.2.1
    (fun rz rx : oneSlotPt S × (HJc × ZPJ) => BJc rz.2.1 rx.2.1 * BZJ rz.2.2 rx.2.2 * KJ rx.1 rz.1)
    (fun s' : oneSlotPt S => PsK s') hG.2.2.2.2.1 hW hG.2.2.2.2.2

set_option maxHeartbeats 8000000 in
set_option linter.unusedVariables false in
/-- **The pinned data of the left reader laws at the slot pieces at inputs of the host of the cell, from the carried
charts, the places and the pinwise law** (Lemmas 13.19, 15.16 and 15.17). -/
theorem rnatBentPinDataLeftSlots_of_carried_at
    {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [inR : Nonempty pair.rightSupport]
    [inL : Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
    (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes cell Lc))
    (J : RNatCell.CellReadersActP cell (cellCodes cell Lc) L) (hLc : cell.OwnCodes Lc)
    (hNc : RNatCodes cell (NpC))
    (hper : 2 < 2 ^ s) (Hz : RNatCell.CentreLetterData cell)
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
    (hδ : ((NpC).familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EbC) rd)
    (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO)
    (hsp : @RNatBentSandwichPlacesLeftAt q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz
      Cd k' R' X hmem H HL LR hHA _hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B)
    (hlaw : @RNatBentPieceLawLeftCarriedAt q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz
      Cd k' R' X hmem H HL LR hHA _hcnt hK hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B)
    (hparts : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
        (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces),
      RecordDatum.ocut (RbJ) c₀ (rdWJ a) ≠ 0 →
      ∀ (sp : (IbJ).datum.SlotPiece) (hp : (IbJ).datum.slotMateEquiv.symm a = Sum.inl sp),
      RNatCell.HeadsAtOpened.SandwichPlaces (cell := cell) (H := H) (HL := HL) (LR := LR) a sp
        (RNatCell.slotPiece_lt_readerCount_of_reading hζ sp) (gJ) →
      ∃ (jL jR jJ jZ : Cd.PlaceQ)
        (yL : ((NC).family.code (Sum.inl false)).H → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yL h t) = R'.image ⟨Sum.inl false, h⟩ jL t ())
        (yR : ((NC).family.code (Sum.inl true)).H → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yR h t) = R'.image ⟨Sum.inl true, h⟩ jR t ())
        (yJ : HJc → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yJ h t) = R'.image ⟨SJc, h⟩ jJ t ())
        (yZ : ZPJ → (RbJ).Reg → X.L.K)
        (_ : ∀ h t, X.L.complexEmbedding (yZ h t) = R'.image ⟨Sum.inr RNatSort.centre, h⟩ jZ t ())
        (φL : S.outer.X false ≃ S.outer.X (Fine.lastTwo cell.O.sort 0))
        (φR : S.outer.X true ≃ S.outer.X (Fine.lastTwo cell.O.sort 1))
        (_ : ∀ s' : oneSlotPt S, RNatCell.cellPinsEquiv cell s' = (φL s'.1, φR s'.2))
        (_ : ∀ x, aYJ x = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0 (φL x))
        (_ : ∀ y, bYJ y = RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1 (φR y))
        (_ : ∀ (s' : oneSlotPt S) (z : HJc × ZPJ),
          mulRJ (FsJs s') (AJp z) = ∑ x, ∑ s'', dCell s' z x s'' • (mulRJ (AJp x) (FsJs s'')))
        (σ : oneSlotPt S × (HJc × ZPJ) →
          Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
        (_ : wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (HJc × ZPJ), (mulRJ (AJp x.2) (FsJs x.1)) ⊗ₖ σ x)
        (hx : oneSlotPt S × (HJc × ZPJ) → (RbJ).Reg → X.L.K)
        (ρ : oneSlotPt S × (HJc × ZPJ) →
          Matrix (WordIdx (RbJ).letterDim [baseWJ a]) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
        (_ : (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ x, ((RbJ).rightMul (hx x)).map X.L.complexEmbedding ⊗ₖ ρ x)
        (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), mulRJ (AJp x.2) (FsJs x.1) = ((RbJ).rightMul ((RbJ).prod c₀ (hx x))).map
          X.L.complexEmbedding)
        (_ : ∀ x : oneSlotPt S × (HJc × ZPJ), σ x = B.data.pieceU a * ρ x * (B.data.pieceU a)ᴴ)
        (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ),
        ∀ x : oneSlotPt S × (HJc × ZPJ), ρ x = ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
          (SLc false t.1.1.1 * SLc true t.1.1.2 *
            (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
            (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc)
    (hwl : ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    ∀ c₀ (hc0 : ((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC)
        (Set.range wemb)).IsAtom c₀)
      (hζ : ∑ i, (RbJ).reading i * c₀ i = 1) (a : Fin (IbJ).datum.slotMatePieces)
      (hv : @Eq (LtJ) (vWJ a) (typed% (LtJ) (RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))))
      (hu : @Eq (LtJ) ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)
          (typed% (LtJ) (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ))))),
      wordMatChart (lawsbJ) (RecordVacua.wholeFusedLact (PremC).bp (PremC).ξ (tyKJ).1 (PremC).hH
          ((PremC).Fl.side dWJ (base := baseWJ) a)) =
        ∑ s : oneSlotPt S, rightMulM (Cd.compMul R'.ι)
            (((RbJ).slotAction ((RNatCell.bentCellOrbit cell (NC) R' X (EJ)).shift (tyKJ).1)).map
              X.L.complexEmbedding *ᵥ
              fun t => ((FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd cell.O R').K *
                pairPinCol cell.O.res (RNatCell.cellPairEquiv cell s)) t ()) ⊗ₖ
          (typed% (Matrix (WordIdx (RbJ).letterDim (vWJ a))
              (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a)) ℂ)
            (X.L.complexEmbedding (PremC).ξ • ((Matrix.of fun z y =>
              RNatCell.pairReadAll cell (RNatCell.cellWholeLactT cell (RNatCell.CellWordCode.eOf (KWC)))
                (s, z) (s, y)).submatrix
            (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (wTJ ⊗ wFJ))
            (RNatCell.cellWordEquiv cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))).submatrix
              (Equiv.cast (typed% (WordIdx (RbJ).letterDim (vWJ a) = WordIdx (RnC).letterDim
                (RNatCell.cellWord cell (NC) R' X (EJ) (wTJ ⊗ wFJ))) (congrArg (WordIdx (RbJ).letterDim) hv)))
              (Equiv.cast (typed% (WordIdx (RbJ).letterDim ((PremC).Cw.vacua.host (tyKJ).1 ++ vWJ a) =
                WordIdx (RnC).letterDim (RNatCell.cellWord cell (NC) R' X (EJ) (HBJ ⊗ (wTJ ⊗ wFJ)))) (congrArg
                  (WordIdx (RbJ).letterDim) hu)))))) :
    ∀ (hc : FusedSlotCountsAt B.data.dB X (EbC))
      (hpiece : B.data.PieceTypes)
      (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f => (WFPC).ORealized R'.ι (lawsC) f))
      (hc₀ : ∀ i, (WFPC).URealized R'.ι (lawsC) (B.data.c₀ i) ∧
        (WFPC).URealized R'.ι (lawsC) (RecordDatum.oadj (lawsC) (B.data.c₀ i))),
    (B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw) (B.data.physVacua rd hδ hav hsupp hc₀)
      hc).PinDataLeftSlots
      (RNatCell.CellBentData.premises_pieceTypes rd hδ B.data hsupp (B.data.readers rd hδ hsupp hw)
        (B.data.physVacua rd hδ hav hsupp hc₀) hc hpiece) := by
  intro hc hpiece hw hc₀
  kernel_exact crossApp% (@rnatBentPinDataLeftSlots_of_carried_core) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR
    @inL @S @cell @Lc @L @J @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @_hcnt @hK @hO @hR @hE @hav
    @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ @B @hsp @hlaw @hparts @hwl @hc @hpiece @hw @hc₀

set_option maxHeartbeats 1600000 in
/-- **The pinned data of the left reader laws at the slot pieces from the carried charts, the places and the pinwise
law** (Lemmas 13.19, 15.16 and 15.17). -/
theorem rnatBentPinDataLeftSlots_of_carried (hparts : RNatBentPieceChartsLeftCarriedParts)
    (hsp : RNatBentSandwichPlacesLeft) (hlaw : RNatBentPieceLawLeftCarried) : RNatBentPinDataLeftSlots := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ
  have h₁ := crossApp% (@hsp) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc @hper
    @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore
    @hNB @hNC @hnat @Rr @rd @hδ
  have h₂ := crossApp% (@hlaw) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc
    @hper
    @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ @hcore
    @hNB @hNC @hnat @Rr @rd @hδ
  have h₃ := crossApp% (@hparts) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L (@J) @hLc @hNc
    @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe @hNm @hNu @hZ
    @hcore @hNB @hNC @hnat @Rr @rd @hδ
  have h₄ := crossApp% (@rnatBentWholeLactPins) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL @S @cell @Lc @L
    (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav @hsupp @hN @hNe
    @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ
  bix_let B
  kernel_exact crossApp% (@rnatBentPinDataLeftSlots_of_carried_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR @inL
    @S @cell @Lc @L (@J) @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav
    @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ B h₁ h₂ h₃ h₄

end SymPlGH.Evaluation.Odd.Record
