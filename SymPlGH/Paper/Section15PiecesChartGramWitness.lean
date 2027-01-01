module

public import SymPlGH.Paper.Section15PiecesChartGramListRight
public import SymPlGH.Paper.Section15PiecesChartGramPiece

/-!
# The whole list with both actions for the uncut Gram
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

/-- Closing a doubled-wire map in the chart gives a map of numbered lifts,
including the full-list extension commuting with both list actions. -/
theorem chartGram_lift_realisable {G : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (hG : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R G) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      U₀ U₀ (bundleWC M Z₀) (bundleWC M Z₀) (chartClosedGram B₀ G) := by
  obtain ⟨F, he, hc, hreal, hL, hR⟩ := hG
  have hA := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hW := bundleWC_wire M Z₀
  have hB := chartAction_word_realisable M xfer roots conj keep positive d hpc
  have hh := chart_gram_extension B₀ R.ι R.iso F G he hc
  exact ⟨chartClosedGram B₀ F, hh.2.1, hh.2.2,
    chartClosedGram_realisable M conj keep positive hA hW hB hreal,
    fun z => chartClosedGram_intertwine B₀ (leftMulM Cs.fullMul z) F F (hL z),
    chartGram_list_right M xfer roots conj keep positive d lxfer hpc F hR⟩

/-- The Gram on the printed piece is realisable in the sense of the
whole list with the two actions imposed. -/
theorem pieceChartGram₀_realisable (x : Cs.X pieceSort) :
    LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      U₀ U₀ (bundleWC M Z₀) (bundleWC M Z₀)
      (pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x) :=
  chartGram_lift_realisable M xfer roots conj keep positive d lxfer hpc hper R
    (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
end SymPlGH.Paper.Section15Steps

