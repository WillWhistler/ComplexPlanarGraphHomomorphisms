module

public import SymPlGH.Paper.Section15PiecesChartMixedSwap
public import SymPlGH.Paper.Section15PiecesChartExchangePairs

/-!
# Reading the exchange for the scaled action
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
local notation "BB" => BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc

variable (B W : BB)
  (ι : Matrix (stringWire d (pairWord true)) B.X.Xo ℂ)
  (κ : Matrix (stringWire d (pairWord true)) W.X.Xo ℂ)

set_option maxHeartbeats 460000 in
include lxfer in
/-- Exchange in the read coordinates, including the normalization of the first action. -/
theorem chart_scaled_slices_swap
    (hc : B.X.loopCross true =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ ιᴴ) *
        stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
    (hc' : W.X.loopCross true =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ κᴴ) *
        stringCross d (pairWord true) (loopWord true) *
          (κ ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
    (hi : ιᴴ * ι = 1) (hj : κᴴ * κ = 1) (hp : ι * ιᴴ = pairLoopsProj d true)
    (hq : κ * κᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true))
    (hs : stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ κ) = (κ ⊗ₖ ι) * B.X.cross W.X)
    (D₁ : Matrix (W.L × B.L) (B.L × W.L) ℂ)
    (s : ℂ) (h : B.L) (n : W.L)
    (hrd : ∀ y x, ∑ t, ∑ j, D₁ (j,t) (h,n) • (liftDualRead W.base j y * liftDualRead B.base t x) =
      ∑ z, ∑ w, B.X.cross W.X (y,x) (z,w) • (liftDualRead B.base h z * liftDualRead W.base n w)) :
    (s • ∑ x, pairHatAct d true ι x * (liftDualRead B.base h x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (∑ y, pairHatAct d true κ y * (liftDualRead W.base n y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ∑ t, ∑ j, passageBlock D₁ t h j n •
        ((∑ y, pairHatAct d true κ y * (liftDualRead W.base j y ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) *
          (s • ∑ x, pairHatAct d true ι x * (liftDualRead B.base t x ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))) := by
  have he := chart_pairs_exchange d hi hp hj hq
  have hh := chart_pair_slices_swap M xfer roots conj keep positive d lxfer hpc B W ι κ
    hc hc' hi hj hp hq hs he D₁ h n hrd
  dsimp only at hh
  simp only [placeSlice_liftPairAct B.base, placeSlice_liftPairAct W.base] at hh
  rw [Matrix.smul_mul, hh, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, smul_comm s]
  rfl
end SymPlGH.Paper.Section15Steps

