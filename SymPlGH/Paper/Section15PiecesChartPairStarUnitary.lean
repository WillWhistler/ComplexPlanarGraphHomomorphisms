module

public import SymPlGH.Paper.Section15PiecesChartPairUnitLift
public import SymPlGH.Paper.Section15PiecesChartStarStandard
public import SymPlGH.Paper.Section15PiecesChartGramLeft
public import SymPlGH.Paper.Section15PiecesChartRegularStar

/-!
# The adjoint coefficients of the paired letter are unitary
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

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder



set_option linter.unusedSectionVars false


private theorem chart_gram_scaled_cup (K : FrobCode) (μ : Matrix K.H (K.H × K.H) ℂ)
    (s : ℂ) (hs : s ≠ 0) (hreal : star s = s) (hm : K.m = s⁻¹ • μ) (h : K.H) :
    (placeSlice μ h)ᴴ = ∑ j, K.cup h j • placeSlice μ j := by
  ext i j
  have he := K.star_m_eq_sum_cup j h i
  simp only [hm, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀, hreal, mul_assoc, ← Finset.mul_sum] at he
  rw [Matrix.conjTranspose_apply, Matrix.sum_apply]
  change star (μ j (h, i)) = _
  rw [mul_left_cancel₀ (inv_ne_zero hs) he]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _


private theorem chart_gram_cup_unitary (K : FrobCode) (μ : Matrix K.H (K.H × K.H) ℂ)
    (s : ℂ) (hs : s ≠ 0) (hreal : star s = s) (hm : K.m = s⁻¹ • μ) (hP : K.P = 1)
    (hn : (K.ηᴴ * K.η) () () = (Fintype.card K.H : ℂ)) :
    ∃ A : Matrix K.H K.H ℂ, (∀ h, (placeSlice μ h)ᴴ = ∑ j, A j h • placeSlice μ j) ∧ Aᴴ * A = 1 := by
  refine ⟨Matrix.of (fun j h => K.cup h j), chart_gram_scaled_cup K μ s hs hreal hm, ?_⟩
  have hf := K.frob
  rw [hP] at hf
  exact chart_star_standard hf hn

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UB" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ULC" => unitLiftCol (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)


set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "η₀" => pairsUnit₀ d true (Z₀).X.incl

set_option quotPrecheck false in
set_option hygiene false in
local notation "s₀" => ((loopScale d true : ℝ) : ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((PL).choose_spec.choose * (PL).chooseᴴ)

set_option maxHeartbeats 900000 in
/-- The adjoint coefficients for left multiplication on the paired letter
are a unitary matrix. This assertion is independent of the Gram of a piece. -/
theorem chart_pair_star_unitary (lxfer : LocalToFine D period M.X hl hr) :
    ∃ A : Matrix (Z₀).L (Z₀).L ℂ,
      (∀ h, (placeSlice μ₀ h)ᴴ = ∑ j, A j h • placeSlice μ₀ j) ∧ Aᴴ * A = 1 := by
  have hs : s₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hreal : star s₀ = s₀ := Complex.conj_ofReal _
  obtain ⟨fl,hfl⟩ := chartUnitLift_exists M xfer roots conj keep positive d hpc
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  exact chart_gram_cup_unitary
    (chartLiftCode M xfer roots conj keep positive d hpc
      (PL).choose_spec.choose_spec.1 (PL).choose_spec.choose_spec.2 hfl s₀ hlaws)
    μ₀ s₀ hs hreal rfl rfl (chart_pair_unit_norm_lift M xfer roots conj keep positive d hpc lxfer hfl)

end SymPlGH.Paper.Section15Steps

