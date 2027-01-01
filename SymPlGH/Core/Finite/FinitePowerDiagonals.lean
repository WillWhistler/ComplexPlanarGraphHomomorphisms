module

public import SymPlGH.Core.Finite.FiniteNonnegativePowerSums

/-!
# Finite power diagonals of positive matrices

A diagonal entry of a positive matrix's power is a nonnegative
power sum with spectral weights. A finite sequence of diagonal
readouts is constant at positive powers. Finite power traces force
the matrix to be a projection.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem hermitian_power_diagonal_form
    (A : Matrix I I ℂ) (h : A.IsHermitian) (n : ℕ) :
    A ^ n = (Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) h.eigenvectorUnitary)
      (Matrix.diagonal (fun j => (h.eigenvalues j : ℂ) ^ n)) := by
  conv_lhs => rw [h.spectral_theorem]
  rw [← map_pow, Matrix.diagonal_pow]
  rfl

/-- A complex power diagonal is the real sum of squared unitary
entries times powers of the eigenvalues. -/
theorem hermitian_power_entry_eq_normSq_sum
    (A : Matrix I I ℂ) (h : A.IsHermitian) (n : ℕ) (i : I) :
    (A ^ n) i i =
      ((∑ j, Complex.normSq ((h.eigenvectorUnitary : Matrix I I ℂ) i j) *
        h.eigenvalues j ^ n : ℝ) : ℂ) := by
  let U : Matrix I I ℂ := h.eigenvectorUnitary
  have eq :
      (A ^ n) i i = ∑ j, (h.eigenvalues j : ℂ) ^ n * (U i j * star (U i j)) := by
    rw [hermitian_power_diagonal_form A h n, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, U, mul_assoc, mul_comm]
  rw [eq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]

/-- A positive matrix has constant diagonal readout on positive
powers whenever that readout has finite range. -/
theorem psd_power_diagonal_eq_first_of_finite
    (A : Matrix I I ℂ) (psd : A.PosSemidef) (i : I)
    (finite : (Set.range (fun n : ℕ => (A ^ (n + 1)) i i)).Finite) (n : ℕ) :
    (A ^ (n + 1)) i i = A i i := by
  let weight (j : I) := Complex.normSq ((psd.isHermitian.eigenvectorUnitary : Matrix I I ℂ) i j)
  let base := psd.isHermitian.eigenvalues
  have values : (Set.range (fun n : ℕ => ∑ j, weight j * base j ^ (n + 1))).Finite := by
    apply (finite.image Complex.re).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨(A ^ (k + 1)) i i, Set.mem_range_self k, ?_⟩
    rw [hermitian_power_entry_eq_normSq_sum A psd.isHermitian, Complex.ofReal_re]
  have same := nonnegativePowerSum_eq_first_of_finite weight base
    (fun _ => Complex.normSq_nonneg _) psd.eigenvalues_nonneg values n
  rw [hermitian_power_entry_eq_normSq_sum A psd.isHermitian]
  conv_rhs => rw [← pow_one A, hermitian_power_entry_eq_normSq_sum A psd.isHermitian]
  simpa only [pow_one] using congrArg Complex.ofReal same

/-- A finite-range sequence of positive-power traces of a positive
matrix implies idempotence. -/
theorem psd_idempotent_of_finite_power_traces
    (A : Matrix I I ℂ) (psd : A.PosSemidef)
    (finite : (Set.range (fun n : ℕ => Matrix.trace (A ^ (n + 1)))).Finite) :
    IsIdempotentElem A := by
  have trace (n : ℕ) : Matrix.trace (A ^ n) =
      ((∑ i, psd.isHermitian.eigenvalues i ^ n : ℝ) : ℂ) := by
    rw [hermitian_power_diagonal_form A psd.isHermitian n, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  have hf : (Set.range (fun n : ℕ => ∑ i, (1 : ℝ) * psd.isHermitian.eigenvalues i ^ (n + 1))).Finite := by
    apply (finite.image Complex.re).subset
    rintro _ ⟨k, rfl⟩
    refine ⟨Matrix.trace (A ^ (k + 1)), Set.mem_range_self k, ?_⟩
    rw [trace, Complex.ofReal_re]
    simp
  have spectrum (i : I) :
      psd.isHermitian.eigenvalues i = 0 ∨ psd.isHermitian.eigenvalues i = 1 :=
    finite_nonnegativePowerSums_bases (fun _ => (1 : ℝ)) psd.isHermitian.eigenvalues
      (fun _ => zero_le_one) psd.eigenvalues_nonneg hf i zero_lt_one
  change A * A = A
  rw [← pow_two, hermitian_power_diagonal_form A psd.isHermitian 2]
  conv_rhs => rw [psd.isHermitian.spectral_theorem]
  congr 2
  funext i
  rcases spectrum i with h | h <;> simp [h]

end SymPlGH
