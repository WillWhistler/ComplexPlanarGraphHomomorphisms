module

public import SymPlGH.Paper.Section15PiecesChartMixedSlices
public import SymPlGH.Paper.Section15StepsLiftsOnePlaceCross

/-!
# Exchange of two pair actions by the host and lift identities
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

private theorem chart_cross_compress {A B X Y : Type}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (i : Matrix A X ℂ) (j : Matrix B Y ℂ) (c : Matrix (B × A) (A × B) ℂ)
    (hi : iᴴ * i = 1) (hj : jᴴ * j = 1)
    (hp : c * ((i * iᴴ) ⊗ₖ (j * jᴴ)) = ((j * jᴴ) ⊗ₖ (i * iᴴ)) * c) :
    c * (i ⊗ₖ j) = (j ⊗ₖ i) * ((jᴴ ⊗ₖ iᴴ) * c * (i ⊗ₖ j)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← hp,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, Matrix.mul_assoc j, hi, hj,
    Matrix.mul_one, Matrix.mul_one]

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

include lxfer in
theorem chart_cross_iota :
    stringCross d B.X.word W.X.word * (B.X.incl ⊗ₖ W.X.incl) =
      (W.X.incl ⊗ₖ B.X.incl) * B.X.cross W.X :=
  chart_cross_compress _ _ _ B.X.iso W.X.iso (cross_projections lxfer B.X W.X)

set_option maxHeartbeats 520000 in
include lxfer in
/-- Exchange of the two unscaled actions given the host product identity
and passage through the reads of the two lifts. -/
theorem chart_pair_slices_swap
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
    (he : pairsMul d true * (ι ⊗ₖ κ) =
      pairsMul d true * stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ κ))
    (D₁ : Matrix (W.L × B.L) (B.L × W.L) ℂ)
    (h : B.L) (n : W.L)
    (hrd : ∀ y x, ∑ t, ∑ j, D₁ (j,t) (h,n) • (liftDualRead W.base j y * liftDualRead B.base t x) =
      ∑ z, ∑ w, B.X.cross W.X (y,x) (z,w) • (liftDualRead B.base h z * liftDualRead W.base n w)) :
    let a := Codes.placeSlice (liftPairAct B.base (pairHatAct d true ι))
    let b := Codes.placeSlice (liftPairAct W.base (pairHatAct d true κ))
    a h * b n = ∑ t, ∑ j, D₁ (j,t) (h,n) • (b j * a t) := by
  have hx := stringCross_loop_iota true hi hp
  have hy := chart_stringCross_loop_iota d hj hq
  have hab := chart_mixed_slices M xfer roots conj keep positive d lxfer hpc B W ι κ hc hx
  have hba := chart_mixed_slices M xfer roots conj keep positive d lxfer hpc W B κ ι hc' hy
  dsimp only
  simp only [hab, hba]
  exact chart_mixed_exchange (chartMixedHat d ι κ) (chartMixedHat d κ ι)
    (liftDualRead B.base) (liftDualRead W.base) D₁ (B.X.cross W.X)
    (chartMixedHat_swap d ι κ _ hs he) h n hrd
end SymPlGH.Paper.Section15Steps

