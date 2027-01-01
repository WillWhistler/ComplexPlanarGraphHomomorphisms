module

public import SymPlGH.Paper.Section15PiecesChartPairClosed
public import SymPlGH.Paper.Section15PiecesChartHat
public import SymPlGH.Paper.Section15PiecesChartProductLift
public import SymPlGH.Paper.Section15PiecesChartUnit
public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Multiplication of the ordinary slices of the two grade-zero factors
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

private theorem chart_mul_reindex {H Y Y' : Type} [Fintype H] [Fintype Y] [Fintype Y'] (e : Y' ≃ Y)
    (B : H → Matrix Y Y ℂ) (μ : Matrix H (H × H) ℂ) (h h' : H)
    (hB : B h * B h' = ∑ j, μ j (h,h') • B j) :
    (B h).submatrix e e * (B h').submatrix e e =
      ∑ j, μ j (h,h') • (B j).submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, hB]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

/-- The range used in the chart is the product of the two grade-zero ranges. -/
theorem chartInclusion_range :
    (Z₀).X.incl * (Z₀).X.inclᴴ =
      (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
        (pairSplit d true) (pairSplit d true) := by
  let AA := gradeZeroAlgBundle M xfer roots conj keep positive d hpc
  have h : AA.X.incl * AA.X.inclᴴ = gradeZeroProj d (loopWord true) :=
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2
  have h' := juxt_incl_proj (pairSplit d true) AA.X.incl AA.X.incl
  rw [h] at h'
  exact h'

set_option maxHeartbeats 500000 in
include lxfer in
private theorem chartLift_mul
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (Y : Lifted X)
    (ι : Matrix (stringWire d (pairWord true)) X.Xo ℂ) (hi : ιᴴ * ι = 1)
    (hp : ι * ιᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true))
    (hc : X.loopCross true =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ ιᴴ) *
        stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
    (μ : Matrix Y.Λ.L (Y.Λ.L × Y.Λ.L) ℂ) (h h' : Y.Λ.L)
    (hpr : ∀ x, ∑ g, μ g (h,h') • liftDualRead Y g x =
      ∑ x₁, ∑ x₂, pairsMul₀ d true ι x (x₁,x₂) •
        (liftDualRead Y h x₁ * liftDualRead Y h' x₂)) :
    let B := Codes.placeSlice (liftPairAct Y (pairHatAct d true ι))
    B h * B h' = ∑ j, μ j (h,h') • B j := by
  let a := pairHatAct d true ι
  have hm := chart_pairsMul_iota d hi hp
  have hx := chart_stringCross_loop_iota d hi hp
  have ha := chartHat_pairsMul d S.charts.rightForm S.charts.leftForm true hm hx
  have hh := longerHostHyps M xfer roots conj keep positive d bundleSort hpc X
  have hv := act_mul_of_reads a (liftDualRead Y) μ (pairsMul₀ d true ι) 1 h h'
    (fun x k x' z w' => ι z x' *
      passageBlock (X.loopCross true) x k w' (pairSplit d true z).1)
    (fun z w' => (loopHat d true w')ᵀ ⊗ₖ loopHat d true (pairSplit d true z).2)
    (by rw [inv_one, one_smul]; exact hpr)
    (fun x x' => liftDualRead_pairHatAct M xfer roots conj keep positive d lxfer hpc
      X Y hh true ι h x x') (by rw [hc]; exact ha)
  simpa only [placeSlice_liftPairAct, inv_one, one_smul, a] using hv

set_option maxHeartbeats 640000 in
include lxfer in
/-- The unnumbered slices act multiplicatively for every lift of the
unscaled pair product on the two grade-zero factors. -/
theorem chartSlices_mul
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (h h' : (Z₀).L) :
    B₀ h * B₀ h' = ∑ j, (ml * Uᴴ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) j (h,h') • B₀ j := by
  have hpr := liftDualRead_product hpc hU hml h h'
  exact chart_mul_reindex doubledEquiv
    (Codes.placeSlice (liftPairAct (Z₀).base (pairHatAct d true (Z₀).X.incl)))
    _ h h' (chartLift_mul M xfer roots conj keep positive d lxfer hpc (Z₀).X (Z₀).base
      (Z₀).X.incl (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
      rfl _ h h' hpr)

set_option maxHeartbeats 640000 in
include lxfer in
/-- The actual lifted product together with its chart action law. -/
theorem chartSlices_mul_exists :
    ∃ (U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ)
      (ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ),
      IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U ∧
      IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml ∧
      ∀ h h', B₀ h * B₀ h' = ∑ j, (ml * Uᴴ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) j (h,h') • B₀ j := by
  obtain ⟨U, ml, hU, hml⟩ := chartProductLift_exists M xfer roots conj keep positive d hpc
  exact ⟨U, ml, hU, hml, chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml⟩

end SymPlGH.Paper.Section15Steps

