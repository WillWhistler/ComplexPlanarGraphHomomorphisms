module
public import SymPlGH.Paper.Section15PiecesChartSummandDirectPhysical
public import SymPlGH.Paper.Section15PiecesChartSummandDirectRead
public import SymPlGH.Paper.Section15PiecesChartSummandPhysicalUnder
public import SymPlGH.Paper.Section15PiecesChartSummandCentre

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice sum_kronecker_place kronecker_sum_place)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

private theorem leg_product_reindex {V D H : Type} [Fintype V] [Fintype D] [Fintype H]
    (e : D ≃ V) (a : H → ℂ) (A : H → Matrix V V ℂ) (B : Matrix V V ℂ) (l : H)
    (h : ∑ b, a b • A b = B * A l) :
    ∑ b, a b • (A b).submatrix e e = B.submatrix e e * (A l).submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, ← h]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

private theorem leg_mixed_reindex {V D H K : Type} [Fintype V] [Fintype D] [Fintype H] [Fintype K]
    (e : D ≃ V) (a : K → H → ℂ) (A : H → Matrix V V ℂ) (B : K → Matrix V V ℂ)
    (t : K) (l : H) (h : B t * A l = ∑ k, ∑ b, a k b • (A b * B k)) :
    (B t).submatrix e e * (A l).submatrix e e =
      ∑ k, ∑ b, a k b • ((A b).submatrix e e * (B k).submatrix e e) := by
  simp only [Matrix.submatrix_mul_equiv, h]
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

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

local notation "F₁" => chartDualFactor M xfer roots conj keep positive d hpc
local notation "F₂" => chartWireFactor M xfer roots conj keep positive d hpc
local notation "ρ" => pieceAction M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
local notation "ρ₁" => actionThrough (K := (ZR).code) (K' := (JR).code)
  (centreJLift M xfer roots conj keep positive d hpc) (ρ)
set_option quotPrecheck false in
local notation "ρ₂" => actionThrough (K := (ZR).code) (K' := (JR).code)
  (centreRightLift M xfer roots conj keep positive d hpc) (ρ)
local notation "σ" => placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc)
set_option quotPrecheck false in
local notation "cc" => bundleCross M xfer roots conj keep positive d (ZB) (BA)

private theorem chart_leg_centre (i : (ZB).X.Xo) (x : (BA).X.Xo) :
    ∑ y, (zeroAlgMul M xfer roots conj keep positive d hpc *
      (zeroAlgIncl M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ))) y (i,x) •
        chartLoopRead d (BA).X.incl y =
    (rr)⁻¹ • (chartLoopRead d (ZB).X.incl i * chartLoopRead d (BA).X.incl x) :=
  ChartDirect.loopRead_normalized d (ZB).X.incl (BA).X.incl (BA).X.iso
    (zeroAlgBundle_range M xfer roots conj keep positive d hpc) S.charts.rightForm S.charts.leftForm
    (zeroAlgScale M d) (rr) (zeroAlgScale_ne M d) (zeroAlg_centre_incl M xfer roots conj keep positive d hpc) i x

private theorem chart_leg_exchange (i : (ZB).X.Xo) (x : (BA).X.Xo) :
    chartLoopRead d (ZB).X.incl i * chartLoopRead d (BA).X.incl x =
      ∑ j, ∑ y, (ZB).X.cross (BA).X (y,j) (i,x) •
        (chartLoopRead d (BA).X.incl y * chartLoopRead d (ZB).X.incl j) :=
  ChartDirect.loopRead_exchange d (ZB).X.incl (BA).X.incl (ZB).X.iso
    (centreIota_range M xfer roots conj keep positive d hpc) (BA).X.iso
    (zeroAlgBundle_range M xfer roots conj keep positive d hpc) S.charts.rightForm S.charts.leftForm i x

set_option maxHeartbeats 1250000 in
theorem chart_leg_first (h : (ZB).L) (l : (BA).L) :
    ∑ b, σ h b l • F₁ b = placeSlice (ρ₁) h * F₁ l := by
  rw [chart_centre_first_slice]
  exact leg_product_reindex doubledEquiv (fun b => σ h b l)
    (ChartDirect.firstLeg (chartLoopRead d (BA).X.incl) (liftDualRead (BA).base)) _ l
    (ChartDirect.first_product (chartLoopRead d (BA).X.incl) (chartLoopRead d (ZB).X.incl)
      (liftDualRead (BA).base) (liftDualRead (ZB).base) ((ZB).X.cross (BA).X) _ (σ) (rr)⁻¹
      (chart_leg_under M xfer roots conj keep positive d lxfer hpc)
      (chart_leg_exchange M xfer roots conj keep positive d hpc)
      (chart_direct_centre_product M xfer roots conj keep positive d lxfer hpc)
      (chart_leg_centre M xfer roots conj keep positive d hpc) h l)

set_option maxHeartbeats 1250000 in
theorem chart_leg_second (h : (ZB).L) (l : (BA).L) :
    ∑ b, σ h b l • F₂ b = placeSlice (ρ₂) h * F₂ l := by
  rw [chart_centre_second_slice]
  exact leg_product_reindex doubledEquiv (fun b => σ h b l)
    (ChartDirect.secondLeg (chartLoopRead d (BA).X.incl) (liftDualRead (BA).base)) _ l
    (ChartDirect.second_product (chartLoopRead d (BA).X.incl) (chartLoopRead d (ZB).X.incl)
      (liftDualRead (BA).base) (liftDualRead (ZB).base) _ (σ) (rr)⁻¹
      (chart_direct_centre_product M xfer roots conj keep positive d lxfer hpc)
      (chart_leg_centre M xfer roots conj keep positive d hpc) h l)

set_option maxHeartbeats 1250000 in
theorem chart_leg_mixed (h : (ZB).L) (l : (BA).L) :
    placeSlice (ρ₂) h * F₁ l = ∑ a, ∑ b, cc (b,a) (h,l) • (F₁ b * placeSlice (ρ₂) a) := by
  simp only [chart_centre_second_slice]
  exact leg_mixed_reindex doubledEquiv (fun a b => cc (b,a) (h,l))
    (ChartDirect.firstLeg (chartLoopRead d (BA).X.incl) (liftDualRead (BA).base))
    (fun a => (rr)⁻¹ • ChartDirect.secondLeg (chartLoopRead d (ZB).X.incl) (liftDualRead (ZB).base) a) h l
    (ChartDirect.mixed_product (chartLoopRead d (BA).X.incl) (chartLoopRead d (ZB).X.incl)
      (liftDualRead (BA).base) (liftDualRead (ZB).base) ((ZB).X.cross (BA).X) (cc) (rr)⁻¹
      (chart_leg_under M xfer roots conj keep positive d lxfer hpc)
      (chart_reads_swap M xfer roots conj keep positive d lxfer hpc (ZB) (BA)) h l)

end SymPlGH.Paper.Section15Steps
