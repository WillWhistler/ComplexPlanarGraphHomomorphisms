module

public import SymPlGH.Statement.CoordinateHeight

/-!
# Scaling coordinate bounds by reciprocal natural numbers

The permutation formula for an exact Pfaffian divides a sum of
products by `2^m m!`. This elementary coordinate lemma records the
effect of that rational scalar on a common-denominator bound.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Multiplication by `1 / n` preserves coordinate numerators and
multiplies their common denominator by `n`. -/
theorem Presentation.CoordinateBound.nat_inv_mul {d : ℕ}
    (P : Presentation d)
    {denominator numeratorBound : ℕ} {x : P.K}
    (hbound : P.CoordinateBound denominator numeratorBound x)
    (n : ℕ) (hn : 0 < n) :
    P.CoordinateBound (denominator * n) numeratorBound
      ((n : P.K)⁻¹ * x) := by
  refine ⟨Nat.mul_pos hbound.denominator_pos hn, ?_⟩
  intro i
  obtain ⟨numerator, hcoord, hnum⟩ := hbound.coordinates i
  refine ⟨numerator, ?_, hnum⟩
  have hscalar : ((n : P.K)⁻¹ * x) =
      ((n : ℚ)⁻¹) • x := by
    rw [Algebra.smul_def]
    simp
  rw [hscalar]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hcoord]
  simp [Rat.divInt_eq_div, div_eq_mul_inv, mul_comm, mul_assoc]

end SymPlGH.Statement
