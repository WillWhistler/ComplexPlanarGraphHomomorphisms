module

public import SymPlGH.Evaluation.Odd.Structure.StaticAtlas

/-!
# The product chart

For a unitary matrix `U` on a finite set `V`, the matrices
`E_xx U E_yy U^*`, `x, y ∈ V`, are pairwise orthogonal for the trace inner
product `⟨A, B⟩ = Tr(A^* B)`, and the square norm of `E_xx U E_yy U^*` is
`|U_xy|²`:

  `⟨E_xx U E_yy U^*, E_x'x' U E_y'y' U^*⟩ = [x = x'] [y = y'] |U_xy|²`
  (`productChart_inner`).

When all entries of `U` have the same absolute value, `|U_xy|² = 1/n` with
`n = |V|`, so the chart `e_x ⊗ e_y ↦ E_xx U E_yy U^*` is `n^{-1/2}` times a
unitary from `ℂ^V ⊗ ℂ^V` onto the `V × V` matrices (`productChart_unitary`).
The matrix of the chart in the matrix units of `V × V` is `chartΦ U`
(`chartΦ_column`), the chart of the static atlas (Section 15).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ProductChart

open Matrix SymPlGH.Evaluation.Odd.Structure

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The matrix `E_xx U E_yy U^*` of the product chart at `(x, y)`. -/
def chartMatrix (U : Matrix V V ℂ) (x y : V) : Matrix V V ℂ :=
  Matrix.single x x 1 * U * Matrix.single y y 1 * Uᴴ

theorem chartMatrix_apply (U : Matrix V V ℂ) (x y i k : V) :
    chartMatrix U x y i k = (if i = x then 1 else 0) * U x y * star (U k y) := by
  simp only [chartMatrix, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  by_cases hi : i = x
  · subst hi; simp
  · simp [hi, Ne.symm hi]

/-- The trace inner product of two square matrices, `⟨A, B⟩ = Tr(A^* B)`. -/
def traceInner (A B : Matrix V V ℂ) : ℂ := (Aᴴ * B).trace

/-- **The product chart is orthogonal**: for a unitary `U`,
`⟨E_xx U E_yy U^*, E_x'x' U E_y'y' U^*⟩ = [x = x'] [y = y'] |U_xy|²`. -/
theorem productChart_inner (U : Matrix V V ℂ) (unitary : Uᴴ * U = 1) (x y x' y' : V) :
    traceInner (chartMatrix U x y) (chartMatrix U x' y') =
      if x = x' ∧ y = y' then (Complex.normSq (U x y) : ℂ) else 0 := by
  have un : ∀ l j, ∑ b, star (U b l) * U b j = if l = j then 1 else 0 := by
    intro l j
    have h := congrFun (congrFun unitary l) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp only [traceInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    chartMatrix_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · by_cases hx : x = x'
    · subst hx
      have e : ∑ k, star ((if x = x then (1 : ℂ) else 0) * U x y * star (U k y)) *
          ((if x = x then (1 : ℂ) else 0) * U x y' * star (U k y')) =
          star (U x y) * U x y' * star (∑ k, star (U k y) * U k y') := by
        simp only [ite_true, one_mul, star_mul', star_star, star_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e, un]
      by_cases hy : y = y'
      · subst hy
        simp only [ite_true, star_one, mul_one, and_self]
        rw [Complex.normSq_eq_conj_mul_self]
        rfl
      · simp [hy]
    · simp [hx]
  · intro i _ hi
    exact Finset.sum_eq_zero fun k _ => by simp [hi]
  · simp

/-- The chart `chartΦ U` of the static atlas has the matrix `E_xx U E_yy U^*`
as its column at `(x, y)`, read in the matrix units of `V × V`. -/
theorem chartΦ_column (U : Matrix V V ℂ) (x y i k : V) :
    chartΦ U (i, k) (x, y) = chartMatrix U x y i k := by
  rw [chartMatrix_apply]
  simp only [chartΦ, Matrix.of_apply]

/-- **The product chart is `n^{-1/2}` times a unitary**: for a unitary `U`
on a nonempty set of `n` elements with `|U_xy|² = 1/n` for all `x, y`, the
matrix of `e_x ⊗ e_y ↦ E_xx U E_yy U^*` satisfies
`Φ^* Φ = Φ Φ^* = n^{-1}`. -/
theorem productChart_unitary [Nonempty V] (U : Matrix V V ℂ) (unitary : Uᴴ * U = 1)
    (flat : ∀ i j, star (U i j) * U i j = (Fintype.card V : ℂ)⁻¹) :
    (chartΦ U)ᴴ * chartΦ U = (Fintype.card V : ℂ)⁻¹ • 1 ∧
      chartΦ U * (chartΦ U)ᴴ = (Fintype.card V : ℂ)⁻¹ • 1 :=
  ⟨chartΦ_isometry U unitary flat, chartΦ_coisometry U unitary flat⟩

end SymPlGH.Paper.ProductChart
