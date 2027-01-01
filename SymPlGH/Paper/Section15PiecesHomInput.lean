module

public import SymPlGH.Paper.Section15PiecesHomDimension

/-!
# The trace and chart dimension of the target cut

In the original coordinates the partial trace of the source over the strand
is a multiple of the left support. Restricting by a cut under that support
therefore gives the target trace needed for the right Hom count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker

variable {Λ Y : Type} [Fintype Λ] [Fintype Y] [DecidableEq Y]

/-- Evaluate the target trace by contracting the source against the cut. -/
theorem cut_trace_of_ptr (G : Matrix (Λ × Y) (Λ × Y) ℂ) (L : Matrix Λ Λ ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, G (a,j) (b,j) = d * L a b)
    (e : Matrix Λ Λ ℂ) (he : e * L = e) :
    Matrix.trace ((e ⊗ₖ (1 : Matrix Y Y ℂ)) * G) = d * Matrix.trace e := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, kron_one_mul_apply'']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hptr]
  calc
    _ = d * (e * L) a a := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
    _ = _ := by rw [he]

/-- The chart dimension in the original coordinates supplies the dimension
hypothesis for the Hom count. -/
theorem cut_dim_of_ptr (G : Matrix (Λ × Y) (Λ × Y) ℂ) (L : Matrix Λ Λ ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, G (a,j) (b,j) = d * L a b)
    (e : Matrix Λ Λ ℂ) (he : e * L = e)
    {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (ch : D →ₗ[ℂ] Matrix (Λ × Y) (Λ × Y) ℂ) (hinj : Function.Injective ch)
    (hd : (Module.finrank ℂ D : ℂ) = d ^ 2 * Matrix.trace e) :
    (Module.finrank ℂ (LinearMap.range ch) : ℂ) =
      d * Matrix.trace ((e ⊗ₖ (1 : Matrix Y Y ℂ)) * G) := by
  rw [LinearMap.finrank_range_of_inj hinj, hd, cut_trace_of_ptr G L d hptr e he, sq, mul_assoc]

end SymPlGH.Paper.Section15Steps

