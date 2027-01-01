module

public import SymPlGH.Problem.TwoSorted.TwoSortedDephasedCore
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductForwardFiniteQuery
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionClassRowGram
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientHadamard
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.TwoSorted.TwoSortedCoefficientPalette
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# The Hadamard interaction of the framed core

Both diagonal gauges have finite order, so their complex readings are
unitary. Framing preserves the Hadamard property of the actual
interaction. A denotation-preserving coefficient extension reads the
same ungauged core.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators Matrix

private theorem complex_unitary_of_pow_eq_one {z : ℂ} {period : ℕ}
    (positive : 0 < period) (power : z ^ period = 1) : z ∈ unitary ℂ := by
  have unit : z * star z = 1 :=
    unitPhase_mul_star z (Complex.norm_eq_one_of_pow_eq_one power positive.ne')
  exact Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans unit,unit⟩

/-- The finite-order diagonal gauges preserve a square complex
Hadamard block in the palette's fixed complex embedding. -/
theorem FramedProductData.complex_isHadamard {q : ℕ}
    {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
    (positive : 0 < q)
    (core : (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      P.field.complexEmbedding (P.block i j)).IsHadamard) :
    (show Matrix (Fin q) (Fin q) ℂ from fun i j =>
      P.field.complexEmbedding (D.presentation.block i j)).IsHadamard := by
  have left (i : Fin q) : P.field.complexEmbedding (D.leftGauge i) ∈ unitary ℂ := by
    apply complex_unitary_of_pow_eq_one D.leftPeriodPositive
    rw [← map_pow,D.leftGaugeOrder,map_one]
  have right (j : Fin q) : P.field.complexEmbedding (D.rightGauge j) ∈ unitary ℂ := by
    apply complex_unitary_of_pow_eq_one D.rightPeriodPositive
    rw [← map_pow,D.rightGaugeOrder,map_one]
  let H : Matrix (Fin q) (Fin q) ℂ := fun i j => P.field.complexEmbedding (P.block i j)
  have read : (fun i j => P.field.complexEmbedding (D.presentation.block i j)) =
      gaugeCore H (fun i => P.field.complexEmbedding (D.leftGauge i))
        (fun j => P.field.complexEmbedding (D.rightGauge j)) := by
    funext i j
    change P.field.complexEmbedding (D.leftGauge i * P.block i j * D.rightGauge j) = _
    simp only [gaugeCore,H,map_mul]
  rw [read]
  exact gaugeCore_isHadamard H core positive _ _ left right

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
