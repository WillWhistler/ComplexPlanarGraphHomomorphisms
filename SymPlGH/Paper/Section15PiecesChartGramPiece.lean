module

public import SymPlGH.Paper.Section15PiecesChartGramFull
public import SymPlGH.Paper.Section15PiecesChartGramFrame
public import SymPlGH.Paper.Section15PiecesChartPiece1572
public import SymPlGH.Paper.Section15PiecesProjRealisable

/-!
# The uncut Gram and its positivity law on a printed piece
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

variable (x : Cs.X pieceSort)

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
local notation "P₀" => doubledPass M xfer roots conj keep positive d lxfer hpc R

/-- The chart on the whole piece, before cutting by an end projection. -/
def pieceChartWhole :
    (Fin k × (Z₀).L → ℂ) →ₗ[ℂ] Matrix (Fin k × DW) (Fin k × DW) ℂ :=
  balancedChart (frobRegAlg R) P₀ (Codes.placeSlice B₀) G₀

/-- The uncut Gram of Step 8, closing only the doubled wire. -/
def pieceChartGram₀ : Matrix (Fin k × (Z₀).L) (Fin k × (Z₀).L) ℂ :=
  chartClosedGram B₀ G₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x

set_option maxHeartbeats 460000 in
/-- Equality with the Hilbert–Schmidt Gram on the actual printed piece. -/
theorem pieceChartWhole_gram : (chartLinMatrix Ch)ᴴ * chartLinMatrix Ch = Gr := by
  have hg : RightLin (frobRegAlg R) P₀ P₀ G₀ := by
    intro z
    rw [← numRight_eq_passRightAct M xfer roots conj keep positive d lxfer hpc R z]
    exact pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z
  exact balancedChart_gram R (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
    B₀ G₀ hg (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x)
    (pieceProj_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R x)

theorem pieceChartGram₀_pos : (Gr).PosSemidef := by
  rw [← pieceChartWhole_gram M xfer roots conj keep positive d lxfer hpc R x]
  exact Matrix.posSemidef_conjTranspose_mul_self _

include hper in
/-- The positivity principle before the end cut (Step 8). -/
theorem pieceChartGram₀_power : ∃ l : ℝ, 0 ≤ l ∧ Gr * Gr = (l : ℂ) • Gr :=
  chartGram_power M xfer roots conj keep positive d lxfer hpc hper R
    (pieceProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
    (pieceChartGram₀_pos M xfer roots conj keep positive d lxfer hpc R x)
end SymPlGH.Paper.Section15Steps

