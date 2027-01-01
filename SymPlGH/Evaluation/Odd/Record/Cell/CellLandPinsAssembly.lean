module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLandCutOfReader
public import SymPlGH.Evaluation.Odd.Record.LandPinnedOutput
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A landing pair of blocks at a central cut from the output pins and a right block (Lemma 15.17)

Lemma 15.17 (two position maps, with unrelated labels on the two letters; the lifted vacuum is cut in the opening
by multiplication by its own lifted block unit).

At a central cut `e` and a vacuum `v`, with the cut reader `Θ' = (L_e ⊗ 1) Θ`, the left pinned operator factors
through the output pins (`land_of_pinnedCopy_output`): the left operator of the block `k` lands on the copy when at
every twisted pin `F'_t` the reader lies on a block `P_t` beside `F'_t L_e`, the column is the output projection
`(ξ Q(h', t)) A = A P_t σ_(h')` (`RNatCell.RootOutputLeftAt`), and the pinned place cut of `k` with the slices `σ`
fixes `Θ'`. The right block `k'` is independent of `k` (`RNatCell.RootRightLandAt`). Together they give a landing
pair (`RNatCell.copyMemberLandPair_cut_of_output`). No pin is selected and no transport of the points is used.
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

/-- **A unit factor beside a Kronecker product is absorbed**: if `U = 1`, then `(U ⊗ M) ((X ⊗ 1) Θ) = (X ⊗ M) Θ`. -/
theorem kron_unit_mul_left {r n o : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype o]
    (U X : Matrix r r ℂ) (M : Matrix n n ℂ) (Θ : Matrix (r × n) o ℂ) (hU : U = 1) :
    (U ⊗ₖ M) * ((X ⊗ₖ (1 : Matrix n n ℂ)) * Θ) = (X ⊗ₖ M) * Θ := by
  rw [hU, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- **A factor equal to the identity commutes with everything.** -/
theorem comm_of_eq_one {m : Type} [Fintype m] [DecidableEq m] (T U : Matrix m m ℂ) (hU : U = 1) :
    T * U = U * T := by
  rw [hU, Matrix.mul_one, Matrix.one_mul]

/-- **A fixed point carried along equations**: from `f a V = V`, `a = c`, `c = b` and `V = V'`, `f b V' = V'`. -/
theorem pinsAsm_fix_of_eq {β n m : Type} [Fintype n] (f : β → Matrix n n ℂ) {a c b : β} {V V' : Matrix n m ℂ}
    (h : f a * V = V) (hac : a = c) (hcb : c = b) (hV : V = V') : f b * V' = V' := by
  subst hac
  subst hcb
  subst hV
  exact h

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


/-- **A block beside a register cut on a reader is a block beside the factor on the cut reader**: from
`((F L) ⊗ P) Θ = ((F L) ⊗ 1) Θ`, `((F L₁) ⊗ P)((L ⊗ 1) Θ) = ((F L₁) ⊗ 1)((L ⊗ 1) Θ)` for `L₁ = 1`. -/
theorem kron_support_cutReader {r W : Type} [Fintype r] [DecidableEq r] [Fintype W] [DecidableEq W]
    (F L L₁ : Matrix r r ℂ) (hL₁ : L₁ = 1) (P : Matrix W W ℂ) (Θ : Matrix (r × W) (r × W) ℂ)
    (h : ((F * L) ⊗ₖ P) * Θ = ((F * L) ⊗ₖ (1 : Matrix W W ℂ)) * Θ) :
    ((F * L₁) ⊗ₖ P) * ((L ⊗ₖ (1 : Matrix W W ℂ)) * Θ) =
      ((F * L₁) ⊗ₖ (1 : Matrix W W ℂ)) * ((L ⊗ₖ (1 : Matrix W W ℂ)) * Θ) := by
  subst hL₁
  rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, h]

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **The left input of the landing from the output pins** (Lemma 15.17): at every twisted
pin `F'_t` a block `P` of the letter carrying the reader beside `F'_t L_e`, with the column the output projection
`(ξ Q(h', t)) A = A P σ_(h')` of the slices. -/
def RootOutputLeftAt (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (σ : (zWordCode Y).codeR.H → Matrix (Y1) (Y1) ℂ) : Prop :=
  ∀ (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
    (hv : [dW] = cellWord Y N R' X (Eb) (wT)) t, ∃ P : Matrix (Y1) (Y1) ℂ,
    (((αv * Fs t * βv) * (Rb).leftMulC c₀) ⊗ₖ (P ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))) * Θo =
      (((αv * Fs t * βv) * (Rb).leftMulC c₀) ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo ∧
    ∀ h', A * P * σ h' = (X.L.complexEmbedding (cellTurnedScale Y X) • (Qv) h' t) * A

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **A right block landing on the copy at a central cut** (Lemma 15.17): some block `k'`, independent of
the block on the left, whose carried right operator fixes `(L_e ⊗ (A ⊗ B)) Θ`. -/
def RootRightLandAt (c₀ : (Rb).Reg → X.L.K) (A : Matrix (Y1) (Y1) ℂ) (Bm : Matrix (Y2) (Y2) ℂ)
    (Θo : Matrix ((Rb).Reg × (Y12)) ((Rb).Reg × (Y12)) ℂ) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  ∃ k' : (CuI).vacua.ι v, (RCo k') * (VCo) = VCo

set_option maxHeartbeats 8000000 in
include Np hN hper hNe hNm hNu rest in
/-- **A landing pair of blocks at a central cut from the output pins** (Lemma 15.17): with
`Θ' = (L_e ⊗ 1) Θ`, the left output pins (`RootOutputLeftAt`) and the pinned place
cut of the block `k` with the slices `σ` fixing `Θ'` land the left operator of `k`; the right block is any `k'` of
`RootRightLandAt`. -/
theorem copyMemberLandPair_cut_of_output (hX : (CuI).vacua.RecordLaws)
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
    (hR : RootRightLandAt Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Bm Θo v hH)
    (hD : pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv) σ *
        (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
      ((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) :
    CopyMemberLandPair Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Bm Θo v hH := by
  have hpart := cellBent_twistedPins_sum Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v
  have hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)) := by
    rw [hH]; rfl
  have hv : [dW] = cellWord Y N R' X (Eb) (wT) := rfl
  have h1 : (Rb).leftMulC (Rb).unit = 1 := RecordDatum.leftMulC_unit (lawsb)
  have hβα : βv * αv = 1 := by
    rw [← Matrix.map_mul, (Rb).slotAction_inv_mul (lawsb), Matrix.map_one _ (map_zero _) (map_one _)]
  have hLR1 : ∀ h, (αv * (Rrv) h * βv) * (Rb).leftMulC (Rb).unit =
      (Rb).leftMulC (Rb).unit * (αv * (Rrv) h * βv) := fun h => comm_of_eq_one _ _ h1
  have e0 : ((Rb).leftMulC (Rb).unit ⊗ₖ (A ⊗ₖ Bm)) * (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) =
      ((Rb).leftMulC c₀ ⊗ₖ (A ⊗ₖ Bm)) * Θo :=
    kron_unit_mul_left _ _ (A ⊗ₖ Bm) Θo h1
  refine ⟨k, hR.choose, ?_, kcast% hR.choose_spec⟩
  have e := (cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC
    hNS hNX hcup hpiv Pr hε v k hH (cellTurnedScale Y X)).1
  have e2 := unitValC_cutUnit_turnedSideR_pinned Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hcup
    hpiv (cellTurnedScale Y X) v k hH hu hv
  have hland := land_of_pinnedCopy_output (X.L.complexEmbedding (cellTurnedScale Y X)) αv βv hβα
    (fun s : oneSlotPt S => Fs s) (wv) (Rrv) (Qv) ((Rb).leftMulC (Rb).unit) A Bm σ
    (((Rb).leftMulC c₀ ⊗ₖ (1 : Matrix (Y12) (Y12) ℂ)) * Θo) hpart
    (fun t => (hL hu hv t).elim fun P hP => ⟨P, kron_support_cutReader _ _ _ h1 _ Θo hP.1, hP.2⟩) hLR1 hD
  kernel_exact pinsAsm_fix_of_eq (fun T => leftExtOp (Y2) T) hland (by kernel_refl) (e2.symm.trans e) e0

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
