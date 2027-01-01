module

public import SymPlGH.Paper.Section15PiecesChartMixedHost
public import SymPlGH.Paper.Section15PiecesChartActionMul

/-!
# The product of slices for two distinct lifts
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

set_option maxHeartbeats 450000 in
include lxfer in
/-- Two actions, in either order, evaluated before the final read. -/
theorem chart_mixed_slices
    (hc : B.X.loopCross true =
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ ιᴴ) *
        stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
    (hx :
      ((1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ) ⊗ₖ (ι * ιᴴ)) *
          stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)) =
        stringCross d (pairWord true) (loopWord true) *
          (ι ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)))
    (h : B.L) (n : W.L) :
    Codes.placeSlice (liftPairAct B.base (pairHatAct d true ι)) h *
      Codes.placeSlice (liftPairAct W.base (pairHatAct d true κ)) n =
      chartMixedValue (chartMixedHat d ι κ) (liftDualRead B.base h) (liftDualRead W.base n) := by
  rw [placeSlice_liftPairAct, placeSlice_liftPairAct]
  have hh := longerHostHyps M xfer roots conj keep positive d bundleSort hpc B.X
  exact chart_mixed_mul (pairHatAct d true ι) (pairHatAct d true κ)
    (liftDualRead B.base h) (liftDualRead W.base n) (chartMixedHat d ι κ)
    (fun x k y z w' => κ z y * passageBlock (B.X.loopCross true) x k w' (pairSplit d true z).1)
    (fun z w' => (loopHat d true w')ᵀ ⊗ₖ loopHat d true (pairSplit d true z).2)
    (chartRead_mixed M xfer roots conj keep positive d lxfer hpc B.X B.base hh true κ h)
    (by rw [hc]; exact chartHat_mixed d S.charts.rightForm S.charts.leftForm true κ hx)
end SymPlGH.Paper.Section15Steps

