module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs

/-!
# Passing the unit of a word through a doubled wire

A weighted sum invariant under the passage blocks acts on the remaining
wire by the same weighted sum of operators, placed after the doubled wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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

open SymPlGH.Evaluation.Odd.Codes (sum_kronecker_place kronecker_sum_place)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- A unit vector passing through the doubled wire unchanged can be evaluated
on the family of operators before placing it after that wire. -/
theorem chart_after_pass_unit {T : Type} [Fintype T] [DecidableEq T]
    (U : List (LiftObj M xfer roots conj keep positive d hpc))
    (v : wordL M xfer roots conj keep positive d hpc U → ℂ)
    (K : wordL M xfer roots conj keep positive d hpc U → Matrix (Fin k × T) (Fin k × T) ℂ)
    (hv : ∀ w', ∑ w, v w • passBlockDW M xfer roots conj keep positive d hpc U w w' =
      v w' • (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) :
    ∑ w, v w • afterPassDW M xfer roots conj keep positive d lxfer hpc R U w K =
      afterDoubled M xfer roots conj keep positive d lxfer hpc R (∑ w, v w • K w) := by
  have h : (∑ w, v w • ∑ w', passBlockDW M xfer roots conj keep positive d hpc U w w' ⊗ₖ K w') =
      (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ (∑ w, v w • K w) := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, kronecker_sum_place]
    refine Finset.sum_congr rfl fun w' _ => ?_
    simp only [← Matrix.smul_kronecker, ← sum_kronecker_place, hv]
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
  rw [afterDoubled, ← h, submatrix_finsum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [afterPassDW, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rfl

end SymPlGH.Paper.Section15Steps
