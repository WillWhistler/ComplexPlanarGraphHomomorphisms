module

public import SymPlGH.Paper.Section15PiecesChartScaledSwap
public import SymPlGH.Paper.Section15PiecesChartReadsSwap

/-!
# The normalized exchange at the bundle of pairs and the chart bundle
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "J₀" => pairLoopsBundle M xfer roots conj keep positive d hpc true

set_option maxHeartbeats 600000 in
include lxfer in
/-- The normalized action of the bundle of pairs exchanges with the
ordinary chart action by the passage of their two bundles. -/
theorem chart_host_reads_swap :
    ∀ u b,
      ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ •
          ∑ x, pairHatAct d true (J₀).X.incl x * (liftDualRead (J₀).base u x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (∑ y, pairHatAct d true (Z₀).X.incl y * (liftDualRead (Z₀).base b y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ∑ t, ∑ j, passageBlock (bundleCross M xfer roots conj keep positive d (J₀) (Z₀)) t u j b •
        ((∑ y, pairHatAct d true (Z₀).X.incl y * (liftDualRead (Z₀).base j y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
          ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℝ) : ℂ))⁻¹ •
            ∑ x, pairHatAct d true (J₀).X.incl x * (liftDualRead (J₀).base t x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))) := by
  intro u b
  have hp := pairLoopsRange_range (M := M) (d := d) (sort := bundleSort) (pc := pc)
    (FP := fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep true
  have hq := chartInclusion_range M xfer roots conj keep positive d hpc
  have hs := chart_cross_iota M xfer roots conj keep positive d lxfer hpc (J₀) (Z₀)
  have hrd := chart_reads_swap M xfer roots conj keep positive d lxfer hpc (J₀) (Z₀) u b
  exact chart_scaled_slices_swap M xfer roots conj keep positive d lxfer hpc (J₀) (Z₀)
    (J₀).X.incl (Z₀).X.incl rfl rfl (J₀).X.iso (Z₀).X.iso hp hq hs
    (bundleCross M xfer roots conj keep positive d (J₀) (Z₀))
    ((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc true) : ℂ)⁻¹) u b hrd
end SymPlGH.Paper.Section15Steps

