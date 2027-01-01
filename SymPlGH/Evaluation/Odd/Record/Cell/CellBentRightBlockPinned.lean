module

public import SymPlGH.Evaluation.Odd.Record.PassOneToCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyAtPins
public import SymPlGH.Evaluation.Odd.Record.OneLetterPinnedRight
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutUnitCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockData
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinned
public import SymPlGH.Evaluation.Odd.Record.PinnedCopyAct
public import SymPlGH.Evaluation.Odd.Record.Cut.CutUnitTurnedPinned
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPasses
public import SymPlGH.Evaluation.Odd.Record.TwistedRightMulComm
public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned right block of a cut unit on the dual wire before the carry (Lemma 15.17)

Lemma 15.17.

The right action of the cut unit of a block on `dᵛ`, before it is carried through `d`, is the pinned double sum
of the twisted pins and right multiplications by the centre images beside the scaled pinned columns
(`RNatCell.cellBent_rightBlock_pinned`).
-/

@[expose] public section

noncomputable section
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

set_option maxHeartbeats 2400000 in
private theorem right_cut_copy_aux (v : (CuI).vacua.V) (i : (CuI).vacua.ι v) :
    RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v i) ((CuI).vacua.unit v) =
      RecordDatum.otwist (lawsb) ((Ob).shift v)
        (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) ((Ab).act ((Ob).shift v)⁻¹ i)) :=
  (Ob).cutAt_unit (Ab) rest.hcd (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO (KW) hNe))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostMul Y N R' X (Eb) hK hO (KW) hNm))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostUnit Y N R' X (Eb) hK hO (KW) hNu))
    (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
      (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) v
    (cellWireCell_openedHostLaws Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) v) i

set_option maxHeartbeats 4300000 in
/-- **The right block of a cut unit on the dual wire is pinned before the carry** (Lemma 15.17). -/
theorem cellBent_rightBlock_pinned (hX : (CuI).vacua.RecordLaws)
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
      ∑ t, ∑ h, ((αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from Fs t) * βv) *
          (αv * (show Matrix (Rb).Reg (Rb).Reg ℂ from (Rrv) h) * βv)) ⊗ₖ
        (∑ b, (wv) (h, b) • (X.L.complexEmbedding (cellTurnedScale Y X) •
          (P₁ t * RecordDatum.colExt [(Rb).dual dW] (Cc (b, b) t)))) := by
  have hB₀ : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have eS := (CuI).vacua.turnedSideLU_eq_otwist (BB) (fun _ => (Ob).shift v) v hH
    (fun b => cellBlockPass Y N R' X (Eb) hK hO b false) (fun b => cellChartRec Y N R' X (Eb) hK hO b)
    (fun _ => rfl) (fun _ => rfl)
  have ec := right_cut_copy_aux Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v k
  have hc₀ := (rest.hcd (jk)).obimod_c
  have hq : ∀ b, (Rb).OBimod (lawsb) (cellBlockPass Y N R' X (Eb) hK hO b false) := fun b =>
    obimod_bentPassDv₀ Y N R' X (Eb) hK hO b (hNB b false)
  have hch : ∀ b, (Rb).OBimod (lawsb) (cellChartRec Y N R' X (Eb) hK hO b) := fun b =>
    obimod_toBend N R' X (Eb) (obimod_realNat Y N R' X (Eb) hK hO (cellChart_actual Y b) (hNC b))
  have hL := RecordDatum.obimod_leftActDv (laws := lawsb) dW (BB).hdd
  have hS₀ : (Rb).OBimod (lawsb) (S0L) := by
    kernel_exact
      (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp hL
        (RecordDatum.obimod_otensor (hch false) (RecordDatum.obimod_oid (lawsb) [(Rb).dual dW])))
          (RecordDatum.obimod_oadj (lawsb) (hq false)))
        (RecordDatum.obimod_otensor (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp hL
            (RecordDatum.obimod_otensor (hch true) (RecordDatum.obimod_oid (lawsb) [(Rb).dual dW])))
            (RecordDatum.obimod_oadj (lawsb) (hq true)))
          (RecordDatum.obimod_oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])))
  have hp₀ : ∀ c, (Rb).OBimod (lawsb) ((p₀) c) := fun c =>
    obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
      (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) c
  have hE_b : (Rb).OBimod (lawsb) (eH) :=
    obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO (KW) hNe)
  have a := RecordDatum.RecordVacua.unitValC_stateActRO_cutUnit_turnedSideL hX hB₀ (cellTurnedScale Y X) v k hH
    ((Ob).shift v) hS₀.1 eS hc₀ ec
  have ha := RecordDatum.pass_one_to_cable hE_b hp₀ hc₀ hce ((Rb).dual dW) hpassR
  have hcf := unitValC_centreCopy_at_pins Y N R' (zWordCode Y) X (Eb) hK hO hF (cellBlockRoot Y X) (jk)
  have h1 := RecordDatum.one_letter_pinned_right (laws := lawsb) ((Rb).dual dW) hc₀ hS₀
    (RecordDatum.obimod_letterCable (lawsb) hE_b hp₀ [(Rb).dual dW]) ha (X.L.complexEmbedding (cellTurnedScale Y X))
    ((Ob).shift v) (fun s : oneSlotPt S => Fs s) (cellPinFactor_mul Y N R') P₁ hP₁ (wv) (Rrv)
    (fun b t => Cc (b, b) t) hcf
  kernel_exact a.trans h1

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
