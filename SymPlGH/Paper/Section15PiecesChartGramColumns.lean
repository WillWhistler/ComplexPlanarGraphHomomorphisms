module

public import SymPlGH.Paper.Section15PiecesChartGramCore
public import SymPlGH.Paper.Section15PiecesChartLinearity
public import SymPlGH.Paper.Section15PiecesChartTraceUnit

/-!
# Unit columns and the closed chart Gram
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes

variable {U H Y : Type} [Fintype U] [DecidableEq U] [Fintype Y]

/-- One block column of the chart action next to the numbering wire. -/
def chartActionColumn (B : Matrix Y (H × Y) ℂ) (a : U × H) : Matrix (U × Y) Y ℂ :=
  (chartActBeside U B).submatrix id (fun y => (a,y))

theorem chartClosedGram_apply (B : Matrix Y (H × Y) ℂ) (F : Matrix (U × Y) (U × Y) ℂ)
    (a b : U × H) :
    chartClosedGram B F a b = ((chartActionColumn B a)ᴴ * F * chartActionColumn B b).trace := by
  simp only [chartClosedGram, SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    chartActionColumn, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]

variable [Fintype H] [DecidableEq H] [DecidableEq Y]

/-- The balanced chart on a basis vector needs no passage on unit columns. -/
theorem chartLift_mul_unitCols (A : RegAlgebra U ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage U Y ℂ) (hp : P.PassUnit A) (B : Matrix Y (H × Y) ℂ) (a : U × H) :
    liftChart A P (placeSlice B) (Pi.single a 1) * unitCols A = chartActionColumn B a := by
  change balancedCore A P (chartSliceSum A (placeSlice B) _) * unitCols A = _
  rw [balancedCore_mul_unitCols A hmu P hp]
  obtain ⟨i,h⟩ := a
  ext ⟨j,v⟩ w
  rw [chartSliceSum_unitCols A hmu]
  change _ = chartActBeside U B (j,v) ((i,h),w)
  rw [chartActBeside_apply]
  by_cases e : j = i
  · subst j
    simp [Pi.single_apply, placeSlice]
  · simp [e]
end SymPlGH.Paper.Section15Steps

