module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRootPair
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandRootAgree
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A landing pair of blocks at a central cut from the data of a piece in agreement form (Lemma 15.17)

Lemma 15.17 (it suffices to check this after the copied relative unit).

`RNatCell.RootLandPieceDataA`: as `RootLandPieceData`, with the slices and the column of the centre at the copied pin
agreeing on the pin block (`A σ_(h') P = ξ Q_(h', t₀) A P`) in place of one scalar; the copies of the block may read the
slice by different scalars. `RNatCell.copyMemberLandPair_of_rootDataA`: the landing pair, the left landing from
`cellBent_landL_root_agree`, the right one as before (`cellBent_landR_root_cut`).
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
  Notation.TLo Notation.CopyCoords Notation.VCo Notation.LX Notation.HB Notation.wT Notation.PbS Notation.HU
  Notation.PbC Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.Qv Notation.Y2_Y12 Notation.x2 Notation.eJ
  SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ Notation.W2_cab_etc Notation.Y1 Notation.S0u_S0L_etc


set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The data of a piece at a central cut not consumed from the frame, in agreement form** (Lemma 15.17): as
`RootLandPieceData`, with the slice and the column at the copied pin agreeing on the pin block instead of acting by
one scalar. -/
def RootLandPieceDataA (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  ∃ (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) (Pb : Matrix (Y1) (Y1) ℂ),
    Aᴴ * A = 1 ∧ Bmᴴ * Bm = 1 ∧
    ((Rb).leftMulC c₀ ⊗ₖ (Pb ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo =
      ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo ∧
    (∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
      (hv : [dW] = cellWord Y N R' X (Eb) (wT)) h',
      A * σ h' * Pb = (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' (oneSlotRefPt S)) * A * Pb) ∧
    (∃ k : (CuI).vacua.ι v, pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ * Θo = Θo) ∧
    (∀ PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ,
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s →
      ∃ k : (CuI).vacua.ι v,
        pinnedPlaceCutJ αv βv (wv) (Rrv)
            (fun h' => (A ⊗ₖ Bm)ᴴ *
              (X.L.complexEmbedding (cellTurnedScale Y X) • (QJ) h' (oneSlotRefPt S)) * (A ⊗ₖ Bm)) *
            (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
          ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) ∧
    ∃ PG₂ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim (x2))
        (WordIdx (Rb).letterDim ((CuI).vacua.host v ++ (x2))) ℂ,
      (Rb).unitValC (lawsb) (G2) = ∑ s, Fs s ⊗ₖ PG₂ s

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
