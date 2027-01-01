module

public import SymPlGH.Paper.Section15PiecesChartSingleWire
public import SymPlGH.Paper.Section15PiecesChartSingleList

/-!
# Realisability for singleton words of bundles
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

/-- Pass from a map of lifts to the same map in the singleton coordinates.
The full-list witness, both extension identities and both list actions are
transported by the same equivalence. -/
theorem chartSingle_real (B B' : Obj) (f : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hf : LiftRealisable M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B') f) :
    WordRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (U := [B]) (U' := [B']) (f.submatrix (sL B') (sL B)) := by
  rcases hf with h | ⟨F, he, hc, ⟨c, hn, hF⟩, hl, hr'⟩
  · left
    rw [h]
    rfl
  let s := Equiv.prodCongr (Equiv.refl Cs.frameCode.H) (sW B)
  let t := Equiv.prodCongr (Equiv.refl Cs.frameCode.H) (sW B')
  right
  refine ⟨F.submatrix t s, ?_, ?_, ⟨c, hn, ?_⟩, ?_, ?_⟩
  · rw [chart_relabel_kron _ (sW B), chart_relabel_kron _ (sW B'),
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, he]
  · unfold chartSingleLift
    rw [chart_relabel_kron _ (sW B'), chart_relabel_kron R.ι (sW B'),
      chart_relabel_kron R.ι (sW B), Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hc]
  · exact chartSingle_wire M xfer roots conj keep positive d lxfer hpc hper B B' (c • F) hF
  · intro x
    rw [chart_relabel_kron _ (sW B'), chart_relabel_kron _ (sW B),
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hl]
  · intro z
    rw [chartSingle_list_right M xfer roots conj keep positive d lxfer hpc Cs B' z,
      chartSingle_list_right M xfer roots conj keep positive d lxfer hpc Cs B z]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hr']
end SymPlGH.Paper.Section15Steps

