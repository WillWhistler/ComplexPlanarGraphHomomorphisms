module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandPinsAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The left block landing at a central cut from the output pins (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication by its own lifted block unit).

`RNatCell.RootLeftLandAt`: a block `k` whose left operator fixes the copy `(1 ⊗ (A ⊗ B)) Θ'` of the cut reader
`Θ' = (L_e ⊗ 1) Θ`. It follows from the left output pins and the fix of `Θ'` by the pinned place cut of `k`
(`RNatCell.rootLeftLandAt_of_output`, through `land_of_pinnedCopy_output` with register factor `1`).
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

open scoped Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.Qv Notation.Y2_Y12 Notation.Y1 Notation.x2
  Notation.S0u_S0L_etc Notation.eJ SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.QJ


set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **A left block landing on the copy of the cut reader** (Lemma 15.17): a block `k` whose left operator fixes
`(1 ⊗ (A ⊗ B)) Θ'`, `Θ' = (L_e ⊗ 1) Θ`. -/
def RootLeftLandAt (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  ∃ k : (CuI).vacua.ι v, (LX (TLo k)) * (((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) *
      (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo)) =
    ((1 : Matrix (Rb).Reg (Rb).Reg ℂ) ⊗ₖ (A ⊗ₖ Bm)) * (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo)

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The left block landing on the copy of the cut reader from the output pins** (Lemma 15.17): the left output
pins (`RootOutputLeftAt`) and the pinned place cut of the block `k` with the slices `σ`
fixing `Θ'`. -/
theorem rootLeftLandAt_of_output (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ)
    (k : (CuI).vacua.ι v) (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ)
    (hL : RootOutputLeftAt Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Θo v σ)
    (hD : pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ *
        (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
      ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) :
    RootLeftLandAt Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Bm Θo v hH := by
  have hpart := cellBent_twistedPins_sum Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v
  have hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)) := by
    rw [hH]; rfl
  have hv : [dW] = cellWord Y N R' X (Eb) (wT) := rfl
  have hβα : βv * αv = 1 := by
    rw [← Matrix.map_mul, (Rb).slotAction_inv_mul (lawsb), Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨k, ?_⟩
  have e := (cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC
    hNS hNX hcup hpiv Pr hε v k hH (cellTurnedScale Y X)).1
  have e2 := unitValC_cutUnit_turnedSideR_pinned Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hcup
    hpiv (cellTurnedScale Y X) v k hH hu hv
  have hland := land_of_pinnedCopy_output (X.L.complexEmbedding (cellTurnedScale Y X)) αv βv hβα
    (fun s : oneSlotPt S => Fs s) (wv) (Rrv) (Qv) (1 : Matrix (Rb).Reg (Rb).Reg ℂ) A Bm σ
    (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) hpart
    (fun t => (hL hu hv t).elim fun P hP => ⟨P, kron_support_cutReader _ _ _ rfl _ Θo hP.1, hP.2⟩)
    (fun h => comm_of_eq_one _ _ rfl) hD
  kernel_exact pinsAsm_fix_of_eq (fun T => leftExtOp (Y2) T) hland (by kernel_refl) (e2.symm.trans e) rfl

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
