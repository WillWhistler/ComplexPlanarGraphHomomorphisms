module
public import SymPlGH.Paper.Section15PiecesChartSummandDirectCore
public import SymPlGH.Paper.Section15CentreMarginalSlices
public import SymPlGH.Paper.Section15CentreInPairsCentral

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice FrobCode sum_kronecker_place kronecker_sum_place)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "JB" => pairLoopsBundle M xfer roots conj keep positive d hpc true
set_option quotPrecheck false in
set_option hygiene false in
local notation "rr" => centreRoot M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ZR" => centreWithProduct M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "JR" => pairLoopsWithProduct M xfer roots conj keep positive d hpc true

set_option quotPrecheck false in
set_option hygiene false in
local notation "Jrat" => centreInsertRatio M xfer roots conj keep positive d hpc
local notation "VV" => Fin q × Fin q
local notation "ι₀" => (1 : Matrix (Fin q) (Fin q) ℂ)

set_option maxHeartbeats 1000000 in
theorem chart_right_pair_hat (z : (ZB).X.Xo) :
    ∑ x, centreRightMap M xfer roots conj keep positive d hpc x z •
        pairHatAct d true (JB).X.incl x =
      (Jrat) • (ι₀ ⊗ₖ chartLoopRead d (ZB).X.incl z) := by
  let f : Matrix (JB).X.Xo (ZB).X.Xo ℂ := centreRightMap M xfer roots conj keep positive d hpc
  let iZ : Matrix (stringWire d (loopWord true)) (ZB).X.Xo ℂ := (ZB).X.incl
  let iJ : Matrix (stringWire d (pairWord true)) (JB).X.Xo ℂ := (JB).X.incl
  have he : iJ * f =
      (Jrat) • (pairRightIns d true * iZ) := by
    unfold iJ iZ f centreRightMap
    rw [Matrix.mul_smul, incl_centreRight₀ (d := d) (b := true)
      (centreIncl_iso (M := M) (xfer := xfer) (roots := roots) (conj := conj)
        (keep := keep) (positive := positive) (d := d) (hpc := hpc))
      centreIncl_range pairLoopsIncl_range]
  calc ∑ x, f x z • pairHatAct d true (JB).X.incl x
      = ∑ t, (iJ * f) t z •
          pairCoordHat d true t := by
        simp only [Matrix.mul_apply, pairHatAct_eq_sum, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    _ = _ := by
      rw [he, ← (pairSplit d true).symm.sum_comp, Fintype.sum_prod_type]
      have h1 : (ι₀ : Matrix (Fin q) (Fin q) ℂ) = ∑ w, (loopHat d true w)ᵀ := by
        rw [← Matrix.transpose_sum, sum_loopHat, Matrix.transpose_one]
      conv_rhs => rw [h1]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, pairRightIns, Matrix.of_apply,
        Equiv.apply_symm_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        pairCoordHat, chartLoopRead, sum_kronecker_place]
      simp only [kronecker_sum_place, Matrix.kronecker_smul, Finset.smul_sum, smul_smul]
      rfl

private theorem through_leg {Y Y' : Type} [Fintype Y] [DecidableEq Y]
    {K K' : FrobCode} (φ : Y → Y') (f : Matrix K'.H K.H ℂ)
    (A : Matrix Y' (K'.H × Y') ℂ) (B : Matrix Y' (K.H × Y') ℂ) (j : ℂ) (t : K.H)
    (e : ∀ o i, ∑ l, f l t * A o (l,i) = B o (t,i)) :
    placeSlice (actionThrough (K := K) (K' := K') f
      ((j • A).submatrix φ (Prod.map id φ))) t = (j • placeSlice B t).submatrix φ φ := by
  ext o i
  change ∑ l, f l t * (j * A (φ o) (l, φ i)) = j * B (φ o) (t, φ i)
  simp only [mul_left_comm _ j, ← Finset.mul_sum, e]

set_option maxHeartbeats 1100000 in
private theorem through_piece_read {f : Matrix (JB).X.Xo (ZB).X.Xo ℂ}
    {fl : Matrix (JB).L (ZB).L ℂ} (h : IsLiftOf (ZB).base (JB).base f fl)
    (A : (ZB).X.Xo → Matrix (VV) (VV) ℂ)
    (hf : ∀ z, ∑ x, f x z • pairHatAct d true (JB).X.incl x = (Jrat) • A z)
    (t : (ZB).L) :
    placeSlice (actionThrough (K := (ZR).code) (K' := (JR).code) fl
      (pieceAction M xfer roots conj keep positive d lxfer hpc)) t =
      ((rr)⁻¹ • (∑ i, A i * (liftDualRead (ZB).base t i ⊗ₖ ι₀))).submatrix doubledEquiv doubledEquiv := by
  let j : ℂ := (((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true)) : ℝ) : ℂ)
  have hj : j ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (pairLoopsScale_pos M xfer roots conj keep positive d hpc true)).ne'
  have hk : j⁻¹ * (Jrat) = (rr)⁻¹ := by
    change j⁻¹ * (j / (rr)) = (rr)⁻¹
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
  let B := pairHatAct d true (JB).X.incl
  let W := fun i => ∑ x, f x i • B x
  have haux : placeSlice (actionThrough (K := (ZR).code) (K' := (JR).code) fl
      (pieceAction M xfer roots conj keep positive d lxfer hpc)) t =
      (j⁻¹ • placeSlice (liftPairAct (ZB).base W) t).submatrix doubledEquiv doubledEquiv := by
    exact through_leg (K := (ZR).code) (K' := (JR).code) doubledEquiv fl
      (liftPairAct (JB).base B) (liftPairAct (ZB).base W) j⁻¹ t
      (fun o i => liftPairAct_through hpc h B o t i)
  have hw : ∀ i, W i = (Jrat) • A i := hf
  rw [haux, placeSlice_liftPairAct]
  simp only [hw, Matrix.smul_mul, ← Finset.smul_sum, smul_smul, hk]

set_option maxHeartbeats 1400000 in
theorem chart_centre_first_slice (h : (ZB).L) :
    placeSlice (actionThrough (K := (ZR).code) (K' := (JR).code) (centreJLift M xfer roots conj keep positive d hpc)
      (pieceAction M xfer roots conj keep positive d lxfer hpc)) h =
    ((rr)⁻¹ • ChartDirect.firstLeg (chartLoopRead d (ZB).X.incl) (liftDualRead (ZB).base) h).submatrix
      doubledEquiv doubledEquiv := by
  refine (through_piece_read M xfer roots conj keep positive d lxfer hpc
    (centreJLift_isLift M xfer roots conj keep positive d hpc)
    (fun z => (chartLoopRead d (ZB).X.incl z)ᵀ ⊗ₖ ι₀)
    (centreLeftMap_pairHat M xfer roots conj keep positive d hpc) h).trans ?_
  simp only [ChartDirect.firstLeg, ← Matrix.mul_kronecker_mul, Matrix.one_mul, sum_kronecker_place]

set_option maxHeartbeats 1400000 in
theorem chart_centre_second_slice (h : (ZB).L) :
    placeSlice (actionThrough (K := (ZR).code) (K' := (JR).code) (centreRightLift M xfer roots conj keep positive d hpc)
      (pieceAction M xfer roots conj keep positive d lxfer hpc)) h =
    ((rr)⁻¹ • ChartDirect.secondLeg (chartLoopRead d (ZB).X.incl) (liftDualRead (ZB).base) h).submatrix
      doubledEquiv doubledEquiv := by
  refine (through_piece_read M xfer roots conj keep positive d lxfer hpc
    (centreRightLift_isLift M xfer roots conj keep positive d hpc)
    (fun z => ι₀ ⊗ₖ chartLoopRead d (ZB).X.incl z)
    (chart_right_pair_hat M xfer roots conj keep positive d hpc) h).trans ?_
  simp only [ChartDirect.secondLeg, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end SymPlGH.Paper.Section15Steps
