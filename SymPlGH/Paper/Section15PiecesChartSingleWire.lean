module

public import SymPlGH.Paper.Section15PiecesChartSingleTensor

/-!
# Reindexing a full-list map on a singleton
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

theorem chart_relabel_kron {I J H H' : Type} [DecidableEq H] [DecidableEq H']
    (P : Matrix I J ℂ) (e : H' ≃ H) :
    P ⊗ₖ (1 : Matrix H' H' ℂ) = (P ⊗ₖ (1 : Matrix H H ℂ)).submatrix
      (Equiv.prodCongr (Equiv.refl I) e) (Equiv.prodCongr (Equiv.refl J) e) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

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
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer Wc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sW" => chartSingleWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "sP" => chartPairLift M xfer roots conj keep positive d hpc k

/-- The same realized list map with both bundles seen as one-letter words. -/
theorem chartSingle_wire (B B' : Obj)
    (F : Matrix (Cs.frameCode.H × B'.L) (Cs.frameCode.H × B.L) ℂ)
    (h : ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (bundleWC M B)).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (bundleWC M B')) F) :
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
      (wordWC M xfer roots conj keep positive d hpc [B])).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor
        (wordWC M xfer roots conj keep positive d hpc [B']))
      (F.submatrix (Equiv.prodCongr (Equiv.refl _) (sW B')) (Equiv.prodCongr (Equiv.refl _) (sW B))) := by
  exact chart_singleton_tensor _ _ _ _ (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
    (bundleWC_wire M B) (bundleWC_wire M B') (legString_wire (M := M) C positive []) F h
end SymPlGH.Paper.Section15Steps

