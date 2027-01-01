module

public import SymPlGH.Paper.Section15PiecesChartLiftStarEx
public import SymPlGH.Paper.Section15PiecesChartActionMul

/-!
# Adjoints of chart slices on the doubled carrier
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

set_option maxHeartbeats 640000 in
include lxfer in
/-- Adjoint closure of the unscaled chart slices, with the cup of the
Frobenius code of the two grade-zero factors as coefficients. -/
theorem chartSlices_star_exists :
    ∃ A : Matrix (Z₀).L (Z₀).L ℂ, ∀ h, (B₀ h)ᴴ = ∑ j, A j h • B₀ j := by
  obtain ⟨U, ml, hU, hml⟩ := chartProductLift_exists M xfer roots conj keep positive d hpc
  obtain ⟨fl, hfl⟩ := chartUnitLift_exists M xfer roots conj keep positive d hpc
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hreal : star (loopScale d true : ℂ) = (loopScale d true : ℂ) := Complex.conj_ofReal _
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  exact chartLiftCode_star_exists M xfer roots conj keep positive d hpc hU hml hfl
    (loopScale d true : ℂ) hlaws (Y := strType q [false, true]) B₀ hs hreal
    (chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml)
    (chartSlices_gram M xfer roots conj keep positive d hpc)
end SymPlGH.Paper.Section15Steps

