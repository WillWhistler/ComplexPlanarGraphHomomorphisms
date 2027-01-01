module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesChartLaws

/-!
# The action of the unit on one letter of a string of pieces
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X pieceSort)

local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

/-- The chart of a letter respects scalar multiplication of its numbering coefficient. -/
theorem chart_letter_smul (c : ℂ) (a : Fin k → ℂ) (l : (Z₀).L) :
    LC x (c • a) l = c • LC x a l := by
  unfold letterChart
  have h : (fun p : Fin k × (Z₀).L => if p.2 = l then (c • a) p.1 else 0) =
      c • (fun p : Fin k × (Z₀).L => if p.2 = l then a p.1 else 0) := by
    funext p
    simp only [Pi.smul_apply, smul_ite, smul_zero]
  rw [h, map_smul]

/-- Summing the chart of a letter against the unit coefficients gives its piece projection. -/
theorem chart_letter_unit (u : (Z₀).L → ℂ) (hu : (∑ l, u l • B₀ l) = 1) :
    (∑ l, u l • LC x (frobRegAlg R).unit l) = G₀ := by
  have he : chartPure (frobRegAlg R).unit u =
      ∑ l, u l • (fun p : Fin k × (Z₀).L => if p.2 = l then (frobRegAlg R).unit p.1 else 0) := by
    funext p
    simp [chartPure, Finset.sum_apply, mul_ite, mul_comm]
  have hL := passLeft_of_passMul (frobRegAlg R) _ (frobRefPass_productLaw R V₀)
  have h := balancedChart_unit (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (frobRefPass R V₀) hL (frobRefPass_unit R V₀) B₀ u hu G₀
    (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x)
  rw [he, map_sum] at h
  simp only [map_smul] at h
  exact h

end SymPlGH.Paper.Section15Steps
