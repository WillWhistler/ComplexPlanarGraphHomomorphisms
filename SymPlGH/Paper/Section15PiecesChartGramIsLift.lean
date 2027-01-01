module

public import SymPlGH.Paper.Section15PiecesChartGramPassed
public import SymPlGH.Paper.Section15PiecesChartRightRestrict

/-!
# The whole Gram is a map of lifts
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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-- The whole Gram of each printed piece is a map of lifts of the algebra
of the two ends. All four conditions hold before any centre cut. -/
theorem pieceChartGram₀_isLiftMap (x : Cs.X pieceSort) :
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := Z₀) (B' := Z₀)
      (pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x) := by
  have h := pieceChartGram₀_realisable M xfer roots conj keep positive d lxfer hpc hper R x
  refine ⟨Or.inr h, ?_, ?_, pieceChartGram₀_pass M xfer roots conj keep positive d lxfer hpc R x⟩
  · intro z
    exact (chartClosedGram_intertwine B₀ (leftMulR (frobRegAlg R) z) _ _
      (numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z)).symm
  · obtain ⟨F, he, hc, -, -, hr'⟩ := h
    let Gr := pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
    have hi := chart_gram_extension_map R.ι R.iso F Gr he hc
    exact chart_right_comm_of_lift R U₀ Gr F hi hr'
end SymPlGH.Paper.Section15Steps

