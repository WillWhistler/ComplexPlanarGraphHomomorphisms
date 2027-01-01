module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandNaturalsOwn
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLiveCut
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentBlockScalarsOps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedCutUnitBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedModLawsOwn
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNonzero
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Util.LandApp
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Util.CtorTerms

/-!
# The operator data of the live slot pieces from the landing of one block (Lemma 15.17)

Lemma 15.17 (the diagonal at the common reference: `κ(j_i ⊗ x) = x p_i`),
Lemmas 15.16 and 15.17.

`RNatCell.CopyMemberLand`: **one block `k₀` whose left turned operator (extended by the identity of `Wᵛ`) and whose
right turned operator (carried through `W`) fix the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` of the range of the cut reader of a
live slot piece**. With the block laws of the actions of the cut units (`RNatCell.cellBent_turnedCutUnit_blocks`, from
the module laws at the cell's own codes, `RNatCell.cellTurnedModLaws_own`) and the nonvanishing of the copy
(`RNatCell.CellBentData.copies_ne_zero`), the landing gives the operator data (`RNatCell.copyMemberOps_of_land`), so
`RNatBentCopyMemberOps` follows from `RNatBentCopyMemberLand` (`rnatBentCopyMemberOps_of_land`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.Ib Notation.yE_RCo
  Notation.TLo Notation.CopyCoords Notation.VCo Notation.LX

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The landing of one block on the copy of the range of the cut reader of a live slot piece** (Lemma 15.17): a block
`k₀` at `v` whose left turned operator `T_(k₀)` (extended by the identity of `Wᵛ`) and whose carried right turned
operator `D_(k₀)` fix `(L_(c₀) ⊗ (A ⊗ B)) Θ`. -/
def CopyMemberLand (c₀ : (Rb).Reg → X.L.K)
    (A : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (Bm : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ) (Θo : CopyCoords) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  ∃ k₀ : (CuI).vacua.ι v, (LX (TLo k₀)) * VCo = VCo ∧ (RCo k₀) * VCo = VCo

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open scoped BentInputs

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

open scoped Notation.NC Notation.NpC Notation.EbC Notation.lawsC Notation.WFPC Notation.KWC Notation.FIC Notation.hFC

set_option maxHeartbeats 8000000 in
/-- **The landing data of the live slot pieces at the cell's own codes** (Lemma 15.17): in the setting of
`RNatBentFrameRest`, at the vacuum `CellBentData.vsel` of each slot and atom, a sort and a slot at each piece, and at
every atom of the scalars
passing the embedded letters and every live slot piece one block landing on the copy of the range of its cut reader
(`RNatCell.CopyMemberLand`). -/
stmt_def RNatBentCopyMemberLand : Prop :=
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
    (_hHZ : cell.CentreCutsTurned L H)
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
    (Rr : RNatCell.CellBentRest cell (NpC) R' X (EbC) hK hO RNatSort.centre hZ (hFC)),
  ∃ (sJ : Fin ((FIC).datum.slotMatePieces) →
      Bool ⊕ (NC).τ)
    (_ : ∀ a, Fin (Fintype.card (Cd.X (sJ a)))),
    ∀ c₀, ((RecordDatum.WireCell.lifts (BIC).data.cw).scalarLetterAlgebra
        (RecordDatum.WireCell.lifts_laws (BIC).data.laws) (Set.range RecordDatum.wemb)).IsReadingAtom c₀ →
      ∀ (b : Fin (FIC).datum.letters)
        (j : Fin ((FIC).datum.readerCount b)),
        (BIC).data.LiveCut c₀ ((FIC).datum.smPieceAt b (some j)) →
        kapp% (RNatCell.CopyMemberLand cell (NpC) R' X (EbC)) hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu
          RNatSort.centre hZ (hFC) Rr c₀
          ((BIC).data.cellPieceA ((FIC).datum.smPieceAt b (some j)))
          ((BIC).data.cellPieceB ((FIC).datum.smPieceAt b (some j)))
          (RNatCell.cellReaderCoords (X := X) (E := EbC) ((FIC).datum.smPieceAt b (some j)))
          ((BIC).data.vsel c₀ ((FIC).datum.slotOfPiece
            ((FIC).datum.smPieceAt b (some j)))) rfl

end SymPlGH.Evaluation.Odd.Record
