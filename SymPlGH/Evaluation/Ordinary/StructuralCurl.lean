module

public import SymPlGH.Evaluation.Ordinary.StructuralBraidLift
public import SymPlGH.Decision.Spaces.CurlTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The curl of the four-cycle is unitary

See Section 17. The curl of the native
four-cycle with the COPY cup is the partial trace `θ(i, j) = Σ_m R((i, m), (j, m))`. When a unitary
`G` diagonalizes the triangle slices (the triangle law, the input of the braid relation), the
triangle law at a repeated corner makes the rows of `G` sum to one, and the curl is `G Gᵀ`
(`secondTrace_fourCycle`), a unitary (`curl_fourCycle_unitary`). At a normalized lift of finite
raw type such a unitary exists (`lift_curl_fourCycle_unitary`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider Matrix
open scoped BigOperators

variable {n : ℕ} (D : TriangleData n) (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ * G = 1)
  (tri : TriangleLaw D.H G)

include hG tri in
/-- The rows of a diagonalizing unitary sum to one. -/
theorem triangleLaw_row_sum (b : Fin n) : ∑ r, G b r = 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast D.order_pos.ne'
  have one : ∀ a, (n : ℂ) * ∑ r, G a r * (star (G a r) * star (G b r)) = 1 := by
    intro a
    rw [← triT_eq D G tri a a b]
    unfold triT
    rw [D.diagonal_one a, star_one, mul_one]
    exact D.entry_unit a b
  have col : ∀ r, ∑ a, G a r * star (G a r) = 1 := by
    intro r
    have := congrFun (congrFun hG r) r
    simp only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have total : (n : ℂ) * ∑ r, star (G b r) = n := by
    calc (n : ℂ) * ∑ r, star (G b r) = ∑ a, (n : ℂ) * ∑ r, G a r * (star (G a r) * star (G b r)) := by
          rw [← Finset.mul_sum]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, col r, one_mul]
      _ = n := by rw [Finset.sum_congr rfl fun a _ => one a]; simp
  have hs : ∑ r, star (G b r) = 1 := by
    have := mul_left_cancel₀ hn (total.trans (mul_one (n : ℂ)).symm)
    exact this
  have := congrArg star hs
  simpa [star_sum] using this

include hG tri in
/-- The columns of a diagonalizing unitary have conjugate sum one. -/
theorem triangleLaw_col_star_sum (r : Fin n) : ∑ m, star (G m r) = 1 := by
  calc ∑ m, star (G m r) = ∑ m, star (G m r) * ∑ s, G m s := by
        simp [triangleLaw_row_sum D G hG tri]
    _ = ∑ s, (Gᴴ * G) r s := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
        exact Finset.sum_comm
    _ = 1 := by simp [hG, Matrix.one_apply]

include hG tri in
/-- **The curl of the four-cycle is `G Gᵀ`.** -/
theorem secondTrace_fourCycle : secondTrace (fourCycle D) = G * Gᵀ := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast D.order_pos.ne'
  ext i j
  simp only [secondTrace, of_apply, fourCycle, Matrix.mul_apply, transpose_apply]
  have term : ∀ m, D.H i m * D.H j m * star (D.H i j) * star (D.H m m) / n =
      ∑ r, star (G m r) * G i r * G j r := by
    intro m
    have := congrArg star (triT_eq D G tri m i j)
    simp only [triT, star_mul', star_star, star_sum, star_natCast] at this
    rw [D.diagonal_one m, star_one, mul_one, D.symmetric i m, D.symmetric j m]
    rw [div_eq_iff hn]
    calc D.H m i * D.H m j * star (D.H i j) = star (D.H i j) * D.H m i * D.H m j := by ring
      _ = _ := this
      _ = _ := by
          rw [mul_comm]
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [term]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, triangleLaw_col_star_sum D G hG tri r, one_mul]

include hG tri in
/-- **The curl of the four-cycle is unitary.** -/
theorem curl_fourCycle_unitary :
    (secondTrace (fourCycle D))ᴴ * secondTrace (fourCycle D) = 1 := by
  rw [secondTrace_fourCycle D G hG tri, conjTranspose_mul]
  have hG' : G * Gᴴ = 1 := mul_eq_one_comm.mp hG
  calc (Gᵀ)ᴴ * Gᴴ * (G * Gᵀ) = (Gᵀ)ᴴ * (Gᴴ * G) * Gᵀ := by simp only [Matrix.mul_assoc]
    _ = (G * Gᴴ)ᵀ := by
        rw [hG, Matrix.mul_one, transpose_mul, conjTranspose_transpose]; rfl
    _ = 1 := by rw [hG', transpose_one]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **The curl of the four-cycle of a normalized lift of finite raw type is unitary.** -/
theorem lift_curl_fourCycle_unitary (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))
    (hdiag : ∀ a, L.core a a = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) :
    (secondTrace (fourCycle (triangleDataOfLift L hdiag)))ᴴ *
      secondTrace (fourCycle (triangleDataOfLift L hdiag)) = 1 := by
  obtain ⟨G, hG, tri⟩ := exists_triangleLaw_unitary L hdiag frt
  exact curl_fourCycle_unitary _ G hG tri

end SymPlGH.Evaluation.Ordinary
