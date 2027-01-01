module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFactorPiecesLeftFac
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsOf
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRefinedFacts
public import SymPlGH.Util.PremisesClose
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRightPinLawSum
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceSummedLaw
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadersSlotsMates
public import SymPlGH.Evaluation.Odd.Fine.PinCableCollapse
public import SymPlGH.Evaluation.Odd.Record.SandwichRowMoves
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMovesBlock
public import SymPlGH.Evaluation.Odd.Record.PlacePinHostMoves
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotPiecePinnedReading
public import SymPlGH.Evaluation.Odd.Record.SandwichCarriedMoves
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistedPinsCarried
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceOwnPartsOfReading
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceOrbitReading
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadCutsOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOwnCodesP
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadersLive
public import SymPlGH.Evaluation.Odd.Record.Bent.BentInputsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremisesPieceTypes
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandTactics
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of a slot piece on right-pinned factors, read from the left-pinned reading by the carried pins
(Lemmas 13.19, 15.16 and 15.17)

Lemmas 15.16 and 15.17 (an old passage can move the
points, and the transported index is used at the far end of a passage), Lemma 13.19.

At a live slot piece of the cell whose old places are the frame points of the last two slots moved by the shift `g_J`
of its corner type (`RNatCell.HeadsAtOpened.SandwichPlaces`), the reader of the piece is read on the left-pinned factors
`F_p R(1 y_h) R(1 y_Z(z))` (`RNatCell.HeadsAtOpened.slotPiece_pinned_reading`). The twisted pins cross the images of
the comparison code and of the centre carried by the conjugate entries of the passages of the last two slots through
these codes (`RNatCell.cellJ_pinsCross`, composed by `RecordDatum.pinsCross_mul`), so the reading is a reading on the
right-pinned factors `R(1 y_x₁) R(1 y_Z(x₂)) F_s` with the slices carried by `d`
(`RecordDatum.leftPinnedChart_eq_carried'`), and the chart of the piece is
`Σ_(s, x) A_x F_s ⊗ σ_(s, x)`, `A_x = R(c₀ y_x₁) R(1 y_Z(x₂))`, `σ = U ρ U†` (`rnatBentPieceChartsLeftCarriedParts`).
No sandwich between distinct pins vanishes, nothing is asked to commute with the pins, and neither the span of the
centre slices nor the block form of the slices of the comparison code is used.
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
open RNatCell (cellAppendEquiv cellPairPassMat cellWv cellW pairReadAll)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC
  Notation.KWC Notation.hFC Notation.PremC Notation.hPC_tyKJ Notation.EJ Notation.IbJ_WbJ_etc Notation.vWJ
  Notation.wTJ_wFJ_etc Notation.hvJ_evC_etc Notation.hhJ_huJ Notation.gJ Notation.aYJ_bYJ_etc Notation.EDagY_YB_etc
  Notation.RngY_WAY_etc SymPlGH.Evaluation.Odd.Record.Notation.ExtCY Notation.CBaseY_EActY RNatCell.Notation.cw
  SymPlGH.Evaluation.Odd.Record.Notation.PosEY Notation.PckJ Notation.FsJ_FsJs Notation.AFJ Notation.HW8J
  Notation.CP8J_PinJ Notation.hhwJ Notation.BZJ Notation.KJ_BJJ Notation.AJo Notation.SJc_HJc Notation.AJp
  Notation.dCell Notation.SLc_eWc

set_option maxHeartbeats 4000000 in
/-- **The chart of a slot piece on right-pinned factors with the carried pins, and its reading**
(Lemmas 13.19, 15.16 and 15.17): at every corner and live slot piece whose old places are at the twisted pins, the
images `y_L`, `y_R`, `y_J`, `y_Z` of the points at four places (the old places identified with the pins of the copied
point pair), the pins crossing the factors `A_x = R(c₀ y_J(x₁)) R(1 y_Z(x₂))` carried by the coefficients
`d(s, z, x, s'') = Σ_(s₁) conj P_J((z₁, s), (s₁, x₁)) conj P_Z((z₂, s₁), (s'', x₂))` of the passages of the last two
slots through the comparison code and the centre, the chart of the piece on the right-pinned factors `A_x F_s` with
slices `σ_(s, x)`, the reading `Σ_x R(h_x) ⊗ ρ_x` of the piece with `R(c₀ h_x) = A_(x₂) F_(x₁)` and `σ = U ρ U†`, and
the slices `ρ_x = Σ_t d(t) (α β act ρ^Z)_t` carried from those of the left-pinned reading. -/
prop_def RNatBentPieceChartsLeftCarriedParts : Prop :=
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
        FsJs s' * AJp z = ∑ x, ∑ s'', dCell s' z x s'' • (AJp x * FsJs s''))
      (σ : oneSlotPt S × (HJc × ZPJ) →
        Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (_ : wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (HJc × ZPJ), (AJp x.2 * FsJs x.1) ⊗ₖ σ x)
      (hx : oneSlotPt S × (HJc × ZPJ) → (RbJ).Reg → X.L.K)
      (ρ : oneSlotPt S × (HJc × ZPJ) →
        Matrix (WordIdx (RbJ).letterDim [baseWJ a]) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
      (_ : (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ x, ((RbJ).rightMul (hx x)).map X.L.complexEmbedding ⊗ₖ ρ x)
      (_ : ∀ x, AJp x.2 * FsJs x.1 = ((RbJ).rightMul ((RbJ).prod c₀ (hx x))).map X.L.complexEmbedding)
      (_ : ∀ x, σ x = B.data.pieceU a * ρ x * (B.data.pieceU a)ᴴ)
      (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ),
      ∀ x, ρ x = ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
        (SLc false t.1.1.1 * SLc true t.1.1.2 *
          (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
          (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc) (BIX)

set_option maxHeartbeats 8000000 in
/-- The chart of a slot piece on right-pinned factors with the carried pins, and its reading, at any inputs `B` of
the host of the cell. -/
theorem rnatBentPieceChartsLeftCarriedParts_at :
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
  ∀ (B : RNatCell.CellBentInputs cell (NpC) R' X (EbC) hK hO),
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
        FsJs s' * AJp z = ∑ x, ∑ s'', dCell s' z x s'' • (AJp x * FsJs s''))
      (σ : oneSlotPt S × (HJc × ZPJ) →
        Matrix (WordIdx (RbJ).letterDim (vWJ a)) (WordIdx (RbJ).letterDim (vWJ a)) ℂ)
      (_ : wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (HJc × ZPJ), (AJp x.2 * FsJs x.1) ⊗ₖ σ x)
      (hx : oneSlotPt S × (HJc × ZPJ) → (RbJ).Reg → X.L.K)
      (ρ : oneSlotPt S × (HJc × ZPJ) →
        Matrix (WordIdx (RbJ).letterDim [baseWJ a]) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ)
      (_ : (RbJ).unitValC (lawsbJ) (rdWJ a) = ∑ x, ((RbJ).rightMul (hx x)).map X.L.complexEmbedding ⊗ₖ ρ x)
      (_ : ∀ x, AJp x.2 * FsJs x.1 = ((RbJ).rightMul ((RbJ).prod c₀ (hx x))).map X.L.complexEmbedding)
      (_ : ∀ x, σ x = B.data.pieceU a * ρ x * (B.data.pieceU a)ᴴ)
      (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j)) (ZPJ × WordIdx X.base.letterDim (X.pairOf j)) ℂ),
      ∀ x, ρ x = ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
        (SLc false t.1.1.1 * SLc true t.1.1.2 *
          (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
          (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO
    hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ B hc hpiece hw hc₀ c₀ hc0 hζ a _ha sp hp hSP
  have hsl := RNatCell.slotPiece_lt_readerCount_of_reading hζ sp
  have hcen : (RbJ).IsCentral c₀ :=
    (((WireCell.lifts (PremC).Cw).scalarLetterAlgebra (WireCell.lifts_laws (PremC).hC) (Set.range wemb)).letterCentral
      hc0.1).1
  have hun : (RbJ).IsCentral (RbJ).unit := isCentral_unit (lawsbJ)
  have hg : ∀ s' x, MatOverL X.L (Cd.gmat s' x) := fun s' x => RNatCell.centreEntries_gmat hE s' x
  have key := RNatCell.HeadsAtOpened.slotPiece_pinned_reading hHA hR hg a sp hp hsl
    (ResolvedChargedData.srtJ (L := L) sp.1) ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1) (Equiv.refl _) (fun _ _ => rfl)
    (gJ)
  take_chain [ρZ, iL, iR, xz, hcut, himp] := key
  take_chain [hposL, hposR] := crossApp% hSP ρZ iL iR xz hcut
  take_chain [yL, hyL, yR, hyR, yJ, hyJ, yZ, hyZ, hrd, hpL, hpR] := crossApp% himp hposL hposR
  -- the twisted pins are the products of the place images
  have hT := RNatCell.cellTwistedPins_placeFactors cell (NC) R' X (EJ) (gJ)
  have hFs : ∀ s' : oneSlotPt S, FsJs s' = aYJ s'.1 * bYJ s'.2 := fun s' =>
    kcast% (ktrans% (hT.1 s') (ktrans%
      (congrArg (fun e => RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 0 e.1 *
        RNatCell.cellPlaceImage cell (NC) R' X (EJ) (gJ) 1 e.2) (RNatCell.cellPinsEquiv_apply cell s'))
      (congrArg₂ (· * ·) (hpL s'.1) (hpR s'.2)).symm))
  -- the twisted pins cross the images of the comparison code and of the centre, carried by the line
  have hP := RNatCell.OwnCodes.family_P hLc L
  have cJ : ∀ {c : (RbJ).Reg → X.L.K}, (RbJ).IsCentral c → ∀ (s' : oneSlotPt S) (z : HJc),
      FsJs s' * ((RbJ).rightMul ((RbJ).prod c (yJ z))).map X.L.complexEmbedding =
        ∑ x, ∑ s'', star (S.outer.framePassage ((NC).newCodeCarrier (RNatSort.comp sp.1)) (Fine.lastTwo cell.O.sort)
          (z, RNatCell.cellPairEquiv cell s') (RNatCell.cellPairEquiv cell s'', x)) •
          (((RbJ).rightMul ((RbJ).prod c (yJ x))).map X.L.complexEmbedding * FsJs s'') := by
    intro c hcc s' z
    exact RNatCell.cellTwistedPins_cross cell (NC) R' X (EJ) hP (RNatSort.comp sp.1)
      ((Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)) hcc yJ hyJ (gJ) s' z
  have cZ : ∀ (s' : oneSlotPt S) (z : ZPJ),
      FsJs s' * ZJ z =
        ∑ x, ∑ s'', star (S.outer.framePassage ((NC).newCodeCarrier RNatSort.centre) (Fine.lastTwo cell.O.sort)
          (z, RNatCell.cellPairEquiv cell s') (RNatCell.cellPairEquiv cell s'', x)) • (ZJ x * FsJs s'') := by
    intro s' z
    exact RNatCell.cellTwistedPins_cross cell (NC) R' X (EJ) hP RNatSort.centre
      ((Fintype.equivFin _).symm xz) hun yZ hyZ (gJ) s' z
  have hcrossC : ∀ {c : (RbJ).Reg → X.L.K}, (RbJ).IsCentral c → ∀ (s' : oneSlotPt S) (z : HJc × ZPJ),
      FsJs s' * (((RbJ).rightMul ((RbJ).prod c (yJ z.1))).map X.L.complexEmbedding * ZJ z.2) =
        ∑ x, ∑ s'', dCell s' z x s'' •
          (((RbJ).rightMul ((RbJ).prod c (yJ x.1))).map X.L.complexEmbedding * ZJ x.2 * FsJs s'') := by
    intro c hcc s' z
    exact pinsCross_mul (fun s' => FsJs s')
      (fun h => ((RbJ).rightMul ((RbJ).prod c (yJ h))).map X.L.complexEmbedding) (fun z => ZJ z)
      (fun s' z x s'' => star (S.outer.framePassage ((NC).newCodeCarrier (RNatSort.comp sp.1))
        (Fine.lastTwo cell.O.sort) (z, RNatCell.cellPairEquiv cell s') (RNatCell.cellPairEquiv cell s'', x)))
      (fun s' z x s'' => star (S.outer.framePassage ((NC).newCodeCarrier RNatSort.centre)
        (Fine.lastTwo cell.O.sort) (z, RNatCell.cellPairEquiv cell s') (RNatCell.cellPairEquiv cell s'', x)))
      (cJ hcc) cZ s' z.1 z.2
  -- the reading on right-pinned factors
  let hxF : oneSlotPt S × (HJc × ZPJ) → (RbJ).Reg → X.L.K := fun x =>
    pinPoint (RbJ) (yL x.1.1) (yR x.1.2) (yJ x.2.1) (yZ x.2.2)
  have hhx : ∀ x, hxF x = pinPoint (RbJ) (yL x.1.1) (yR x.1.2) (yJ x.2.1) (yZ x.2.2) := fun _ => rfl
  let ρF : oneSlotPt S × (HJc × ZPJ) →
      Matrix (WordIdx (RbJ).letterDim [baseWJ a]) (WordIdx (RbJ).letterDim [baseWJ a]) ℂ := fun x =>
    ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
        (SLc false t.1.1.1 * SLc true t.1.1.2 *
          (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
          (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc
  have hρF : ∀ x, ρF x = ∑ t : (oneSlotPt S × HJc) × ZPJ, dCell t.1.1 (t.1.2, t.2) x.2 x.1 •
        (SLc false t.1.1.1 * SLc true t.1.1.2 *
          (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
          (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc :=
    fun _ => rfl
  have hF' : ∀ x : oneSlotPt S × (HJc × ZPJ), ((RbJ).rightMul (hxF x)).map X.L.complexEmbedding =
      ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ x.2.1))).map X.L.complexEmbedding * ZJ x.2.2 * FsJs x.1 :=
    fun x => kcast% (ktrans% (pinned_rightMul_unit_map (lawsbJ) (yL x.1.1) (yR x.1.2) (yJ x.2.1) (yZ x.2.2)).symm
      (congrArg (fun M => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ x.2.1))).map X.L.complexEmbedding * ZJ x.2.2 * M)
        (hFs x.1).symm))
  have hAc : ∀ x : oneSlotPt S × (HJc × ZPJ),
      AJp x.2 * FsJs x.1 = ((RbJ).rightMul ((RbJ).prod c₀ (hxF x))).map X.L.complexEmbedding := fun x =>
    kcast% (ktrans% (congrArg (fun M => AJp x.2 * M) (hFs x.1))
      (pinned_rightMul_map (lawsbJ) hcen (yL x.1.1) (yR x.1.2) (yJ x.2.1) (yZ x.2.2)))
  have hFt : ∀ tₖ : (oneSlotPt S × HJc) × ZPJ, aYJ tₖ.1.1.1 * bYJ tₖ.1.1.2 *
      ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ tₖ.1.2))).map X.L.complexEmbedding * ZJ tₖ.2 =
      FsJs tₖ.1.1 * ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ tₖ.1.2))).map X.L.complexEmbedding * ZJ tₖ.2 := fun tₖ =>
    kcast% (congrArg (fun M => M * ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ tₖ.1.2))).map X.L.complexEmbedding *
      ZJ tₖ.2) (hFs tₖ.1.1)).symm
  have hcar := leftPinnedChart_eq_carried' (fun s' => FsJs s')
    (fun h => ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ h))).map X.L.complexEmbedding) (fun z => ZJ z) dCell
    (hcrossC hun)
    (fun t : (oneSlotPt S × HJc) × ZPJ => aYJ t.1.1.1 * bYJ t.1.1.2 *
      ((RbJ).rightMul ((RbJ).prod (RbJ).unit (yJ t.1.2))).map X.L.complexEmbedding * ZJ t.2)
    hFt
    (fun x => ((RbJ).rightMul (hxF x)).map X.L.complexEmbedding) hF'
    (fun t : (oneSlotPt S × HJc) × ZPJ => (SLc false t.1.1.1 * SLc true t.1.1.2 *
          (X.extendedReadersOfOpened (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)).legAct sp.1 t.1.2 *
          (placeSlice (Y := WordIdx X.base.letterDim (X.pairOf sp.1)) (ρZ sp.1) t.2)ᴴ).submatrix eWc eWc)
  have hrd2 : (RbJ).unitValC (lawsbJ) (rdWJ a) =
      ∑ x, ((RbJ).rightMul (hxF x)).map X.L.complexEmbedding ⊗ₖ ρF x :=
    kcast% (ktrans% hrd hcar)
  -- the chart of the piece
  have hU := B.data.unitValC_pieceφ a
  have hφo := RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ (F := (PremC).Fl) (base := baseWJ) (d := dWJ)
    (PremC).hfl a
  have hrdo := RecordDatum.obimod_wireSmReader (W := WbJ) (IbJ).laws (hWbJ) a
  have hch := RecordDatum.wordMatChart_piece_parts (lawsbJ) hφo hcen hrdo hU hxF ρF hrd2
  have hsum : ∑ x : oneSlotPt S × (HJc × ZPJ), ((RbJ).rightMul ((RbJ).prod c₀ (hxF x))).map X.L.complexEmbedding ⊗ₖ
        (B.data.pieceU a * ρF x * (B.data.pieceU a)ᴴ) =
      ∑ x : oneSlotPt S × (HJc × ZPJ), (AJp x.2 * FsJs x.1) ⊗ₖ (B.data.pieceU a * ρF x * (B.data.pieceU a)ᴴ) :=
    Finset.sum_congr rfl fun x _ =>
      congrArg (fun M => M ⊗ₖ (B.data.pieceU a * ρF x * (B.data.pieceU a)ᴴ)) (hAc x).symm
  have hPc : wordMatChart (lawsbJ) (PckJ a) = ∑ x : oneSlotPt S × (HJc × ZPJ),
      (AJp x.2 * FsJs x.1) ⊗ₖ (B.data.pieceU a * ρF x * (B.data.pieceU a)ᴴ) :=
    kcast% (ktrans% hch hsum)
  exact kex% (⟨Sum.inl false, (Fintype.equivFin _).symm iL⟩) (⟨Sum.inl true, (Fintype.equivFin _).symm iR⟩)
    (⟨ResolvedChargedData.srtJ (L := L) sp.1, (Fintype.equivFin _).symm ((H.pieceEquiv sp.1 ⟨sp.2.val, hsl⟩).1)⟩)
    (⟨Sum.inr RNatSort.centre, (Fintype.equivFin _).symm xz⟩) yL hyL yR hyR yJ hyJ yZ hyZ
    (RNatCell.cellShoreEquiv cell 0) (RNatCell.cellShoreEquiv cell 1) (fun s' => RNatCell.cellPinsEquiv_apply cell s')
    hpL hpR (hcrossC hcen) (fun x => B.data.pieceU a * ρF x * (B.data.pieceU a)ᴴ) hPc hxF ρF hrd2 hAc (fun _ => rfl)
    ρZ hρF

/-- **The chart of a slot piece on right-pinned factors with the carried pins, and its reading, at the cell**
(Lemmas 13.19, 15.16 and 15.17). -/
theorem rnatBentPieceChartsLeftCarriedParts : RNatBentPieceChartsLeftCarriedParts := by
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK
    hO
    hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr rd hδ hc hpiece hw hc₀ c₀ hc0 hζ a ha sp hp hSP
  kernel_exact crossApp% (@rnatBentPieceChartsLeftCarriedParts_at) @q @P @Rp @D @s @C @hs @finite @roots @pair @inR
    @inL @S @cell @Lc @L @J @hLc @hNc @hper @Hz @hLz @Cd @k' @R' @X @hmem @H @HL @LR @hHA @hcnt @hK @hO @hR @hE @hav
    @hsupp @hN @hNe @hNm @hNu @hZ @hcore @hNB @hNC @hnat @Rr @rd @hδ (bix_of% hpiece) @hc @hpiece @hw @hc₀ @c₀ @hc0
    @hζ @a @ha @sp @hp @hSP

end SymPlGH.Evaluation.Odd.Record
