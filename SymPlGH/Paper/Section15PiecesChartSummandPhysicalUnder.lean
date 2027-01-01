module

public import SymPlGH.Paper.Section15PiecesChartSummandDirectCross
public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Reading a compressed loop below the centre
-/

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

private theorem chart_under_restrict
    {W I A V : Type} [Fintype W] [Fintype I] [DecidableEq I] [Fintype A] [Fintype V]
    (P : Matrix (W × I) (I × W) ℂ) (C : Matrix (A × I) (I × A) ℂ) (J : Matrix W A ℂ)
    (T : I → Matrix V V ℂ) (L : W → Matrix V V ℂ)
    (hp : P * ((1 : Matrix I I ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix I I ℂ)) * C)
    (i : I) (x : A)
    (ht : ∀ w, T i * (L w)ᵀ = ∑ j, ∑ v, passageBlock P i j v w • ((L v)ᵀ * T j)) :
    T i * (∑ w, J w x • L w)ᵀ =
      ∑ j, ∑ y, C (y,i) (j,x) • ((∑ v, J v y • L v)ᵀ * T j) := by
  have he (j : I) (v : W) :
      ∑ w, J w x * passageBlock P i j v w = ∑ y, C (y,i) (j,x) * J v y := by
    have h := congrArg (fun M : Matrix (W × I) (I × A) ℂ => M (v,i) (j,x)) hp
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, mul_ite, ite_mul, one_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.mem_univ,
      ite_true, Finset.sum_const_zero] at h
    simpa only [passageBlock, mul_comm] using h
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.mul_sum, Matrix.mul_smul,
    ht, Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, he]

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

include lxfer in
set_option maxHeartbeats 600000 in
/-- The centre reader passes an included loop by the crossing of the two bundles. -/
theorem chart_leg_under (h : (ZB).L) (i : (ZB).X.Xo) (x : (BA).X.Xo) :
    liftDualRead (ZB).base h i * (chartLoopRead d (BA).X.incl x)ᵀ =
      ∑ j, ∑ y, (ZB).X.cross (BA).X (y,i) (j,x) •
        ((chartLoopRead d (BA).X.incl y)ᵀ * liftDualRead (ZB).base h j) :=
  chart_under_restrict ((ZB).X.loopCross true) ((ZB).X.cross (BA).X) (BA).X.incl
    (liftDualRead (ZB).base h) (loopHat d true)
    (ChartDirect.partial_cross d (ZB).X.incl (BA).X.incl (ZB).X.iso
      (centreIota_range M xfer roots conj keep positive d hpc) (BA).X.iso
      (zeroAlgBundle_range M xfer roots conj keep positive d hpc)) i x
    (fun w => liftDualRead_loopHat M xfer roots conj keep positive d lxfer hpc (ZB).X (ZB).base
      (longerHostHyps M xfer roots conj keep positive d bundleSort hpc (ZB).X) true w h i)

end SymPlGH.Paper.Section15Steps
