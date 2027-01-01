module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces

/-!
# The left regular slices of a word

The left action by a word has the same recursion as the action on another
string, using the passage through a copy of the chart bundle itself.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- The slices of the product of two letters are the product of their slices. -/
theorem chart_regular_word_slice {H W : Type} [Fintype H] [Fintype W]
    (X : Matrix (H × W) (W × H) ℂ) (μ : Matrix H (H × H) ℂ) (μw : Matrix W (W × W) ℂ) :
    placeSlice (wordMul X μ μw) = wordSlice (placeSlice μ) X (placeSlice μw) := by
  funext p
  ext i j
  simp only [placeSlice, wordMul, wordSlice, passageBlock, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, id, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm (X _ _)]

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)


local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

/-- The single left regular slice of the empty word is the identity. -/
theorem chart_regular_slice_zero (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) :
    placeSlice (MW μ 0) = fun _ => (1 : Matrix Unit Unit ℂ) := by
  funext x
  ext ⟨⟩ ⟨⟩
  simp [placeSlice, stringMul]

/-- Read the first letter after the remaining word has passed through it. -/
theorem chart_regular_slice_succ (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (n : ℕ) :
    placeSlice (MW μ (n + 1)) = wordSlice (placeSlice μ) (XX n) (placeSlice (MW μ n)) :=
  chart_regular_word_slice (XX n) μ (MW μ n)

end SymPlGH.Paper.Section15Steps
