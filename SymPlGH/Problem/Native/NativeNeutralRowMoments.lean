module

public import SymPlGH.Problem.ChargedTrianglePowerSamples
public import SymPlGH.Problem.Native.NativeNeutralDiagonalClosure

/-!
# Read row moments by positive native unaries

Put a positive parallel power in series with itself and identify
the two outer vertices. A symmetric real table then gives at that
root the sum of its squared entry powers on the declared shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open scoped Classical BigOperators Matrix

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P} {side : Bool}

local instance : Fintype (Colours q r side) := by
  cases side <;> infer_instance

/-- The actual row moment retains a neutral root and every original
private mark from the repeated return. -/
def evenRowMoment (g : NativeNeutralReturn P R side) (n : ℕ) : NativeNeutralUnary P R side :=
  ((g.parallelPowerSucc n).series (g.parallelPowerSucc n)).diagonalClosure

/-- Read the exact field-valued expression before embedding it. -/
theorem evenRowMoment_table (g : NativeNeutralReturn P R side) (n : ℕ)
    (i : Colours q r side) :
    (g.evenRowMoment n).table i = ∑ j : Colours q r side,
      g.table i j ^ (n+1) * g.table j i ^ (n+1) := by
  unfold evenRowMoment
  rw [diagonalClosure_table]
  cases side
  · rw [table_series_column, Matrix.mul_apply]
    simp only [table_parallelPowerSucc]
  · rw [table_series_row, Matrix.mul_apply]
    simp only [table_parallelPowerSucc]

/-- The strictly positive rows of a real nonnegative symmetric
return have the same positive even moments under the native
unary uniformity law. -/
theorem evenRowMoments_eq_of_positiveUnaries
    (g : NativeNeutralReturn P R side) (uniform : NativeNeutralUnary.PositiveValuesConstant P R side)
    (A : Matrix (Colours q r side) (Colours q r side) ℝ)
    (read : ∀ i j, P.field.complexEmbedding (g.table i j) = (A i j : ℂ))
    (symmetric : ∀ i j, A j i = A i j) (nonnegative : ∀ i j, 0 ≤ A i j)
    (positiveDiag : ∀ i, 0 < A i i) (i j : Colours q r side) (k : ℕ) (positive : 0 < k) :
    (∑ v, (A i v^2)^k) = ∑ v, (A j v^2)^k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  refine uniform (g.evenRowMoment n) (fun u => ∑ v, (A u v^2)^(n+1)) ?_ ?_ i j
  · intro u
    rw [evenRowMoment_table, map_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [map_mul, map_pow, map_pow, read u v, read v u, symmetric u v,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, ← pow_two]
  · intro u
    apply lt_of_lt_of_le (pow_pos (pow_pos (positiveDiag u) 2) (n+1))
    exact Finset.single_le_sum
      (f := fun v => (A u v^2)^(n+1))
      (fun v _ => pow_nonneg (pow_nonneg (nonnegative u v) 2) _) (Finset.mem_univ u)

end SymPlGH.TwoSorted.NativeNeutralReturn
