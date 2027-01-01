module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentRightBlockPinned
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePinMoved
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned right block of a cut unit read at the slot of the block (Lemma 15.17)

Lemma 15.17.

The pinned right block of the cut unit of a block `k` on the dual wire, before the carry, with the twisted right
multiplications by the images of the centre read at the slot `k` itself (`RNatCell.cellBent_rightBlock_at_slot`).
-/

@[expose] public section

set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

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
  (E : X.ExtendedReaders)


open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b_2 Notation.rH Notation.s₀b_2

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.HB Notation.wT Notation.jk Notation.Fs Notation.Bc Notation.Cc Notation.Y1 Notation.Y2_Y12 Notation.αv_βv_etc
  Notation.PhiV Notation.yE_RCo Notation.x2 Notation.S0L

set_option maxHeartbeats 4300000 in
/-- **The pinned right block of a cut unit at the slot of the block** (Lemma 15.17). -/
theorem cellBent_rightBlock_at_slot (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (v : (CuI).vacua.V) (k : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hpassR : RecordDatum.ocomp (lawsb) ((p₀) ((Rb).dual dW))
        (RecordDatum.otensor (lawsb) ((c₀b) (jk)) (RecordDatum.oid (lawsb) [(Rb).dual dW])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [(Rb).dual dW]) ((c₀b) (jk)))
    (hce : RecordDatum.ocomp (lawsb) (eH) ((c₀b) (jk)) = (c₀b) (jk))
    (P₁ : oneSlotPt S → Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim ((((AlphY).rword (HostY).obj).map (cw)) ++ [(Rb).dual dW])) ℂ)
    (hP₁ : (Rb).unitValC (lawsb) (RecordDatum.ocomp (lawsb) (S0L)
        (RecordDatum.letterCable (lawsb) (eH) (p₀) [(Rb).dual dW])) = ∑ t, Fs t ⊗ₖ P₁ t) :
    (Rb).unitValC (lawsb) (RecordDatum.stateActRO (lawsb)
        (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v k) ((CuI).vacua.unit v))
        ((CuI).vacua.turnedSideL (BB) (cellTurnedScale Y X) v k hH)) =

      ∑ t, ∑ z, ((αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fs t) * βv) *
        (show Matrix (Rb).Reg (Rb).Reg ℂ from rightMulM X.mB (R'.copyImage (Sum.inr zs) k z))) ⊗ₖ
        (∑ b, (wv) ((Equiv.cast (centreH_eq Y N (zWordCode Y) zs hZ).symm).symm z, b) •
          (X.L.complexEmbedding (cellTurnedScale Y X) •
            (P₁ t * RecordDatum.colExt [(Rb).dual dW] (Cc (b, b) t)))) := by
  have h1 := cellBent_rightBlock_pinned Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC v k hH hpassR
    hce P₁ hP₁
  refine h1.trans ?_
  kernel_exact centre_pin_moved Y N R' (zWordCode Y) X (Eb) hF ((Ob).shift v) k
    (fun t => αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fs t) * βv)
    (fun h t => ∑ b, (wv) (h, b) • (X.L.complexEmbedding (cellTurnedScale Y X) •
      (P₁ t * RecordDatum.colExt [(Rb).dual dW] (Cc (b, b) t))))

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
