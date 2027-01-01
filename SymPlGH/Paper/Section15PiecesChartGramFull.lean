module

public import SymPlGH.Paper.Section15PiecesChartGramPF
public import SymPlGH.Paper.Section15PiecesChartGramExtension
public import SymPlGH.Paper.Section15PiecesChartActReal

/-!
# The positivity principle for the Gram via the whole list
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

/-- A realisable full-list extension of the closed Gram on every doubled
wire. Only the value on the selected isometry is prescribed. -/
theorem chartGram_full_extension {G : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (hG : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R G) :
    ∃ F : Matrix (Cs.frameCode.H × (Z₀).L) (Cs.frameCode.H × (Z₀).L) ℂ,
      (∃ c : ℂ, c ≠ 0 ∧ (liftWC M xfer roots conj keep positive d lxfer hpc hper Cs).Realisable
        (liftWC M xfer roots conj keep positive d lxfer hpc hper Cs) (c • F)) ∧
      liftNumIso M xfer roots conj keep positive d lxfer hpc R * chartClosedGram B₀ G =
        F * liftNumIso M xfer roots conj keep positive d lxfer hpc R := by
  obtain ⟨F, he, hc, hreal, -, -⟩ := hG
  have hA := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hW := bundleWC_wire M (Z₀)
  have hB := chartAction_word_realisable M xfer roots conj keep positive d hpc
  exact ⟨chartClosedGram B₀ F, chartClosedGram_realisable M conj keep positive hA hW hB hreal,
    (chart_gram_extension B₀ R.ι R.iso F G he hc).1⟩

/-- The positivity principle for the closed Gram follows from the list
extension without requiring the selected summand projection to be realisable. -/
theorem chartGram_power {G : Matrix (Fin k × DW) (Fin k × DW) ℂ}
    (hG : DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R G)
    (hs : (chartClosedGram B₀ G).PosSemidef) :
    ∃ l : ℝ, 0 ≤ l ∧ chartClosedGram B₀ G * chartClosedGram B₀ G = (l : ℂ) • chartClosedGram B₀ G := by
  obtain ⟨_, hF, hi⟩ := chartGram_full_extension M xfer roots conj keep positive d lxfer hpc hper R hG
  exact chart_pf_of_extension (liftWC M xfer roots conj keep positive d lxfer hpc hper Cs)
    (C.finite_markedRays_of_rawType finite _)
    (liftNumIso_iso M xfer roots conj keep positive d lxfer hpc R) hF hi hs
end SymPlGH.Paper.Section15Steps

