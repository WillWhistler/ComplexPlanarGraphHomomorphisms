module

public import SymPlGH.Paper.Example.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Orthogonality of a real Hadamard matrix

Rows and columns of a real Hadamard matrix are orthogonal: `H Hᵀ = q I`
implies `Hᵀ H = q I` for a square matrix.
-/

namespace SymPlGH.Paper.Example

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

theorem IsRealHadamard.transpose_mul (hH : IsRealHadamard H) :
    H.transpose * H = (q : ℤ) • (1 : Matrix (Fin q) (Fin q) ℤ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · ext a
    exact a.elim0
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let K : Matrix (Fin q) (Fin q) ℚ := H.map f
  have hK : K * K.transpose = (q : ℚ) • (1 : Matrix (Fin q) (Fin q) ℚ) := by
    have h := congrArg (fun M : Matrix (Fin q) (Fin q) ℤ => M.map f) hH.mul_transpose
    simp only [Matrix.map_mul, Matrix.transpose_map] at h
    rw [h]
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [f]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : K * ((q : ℚ)⁻¹ • K.transpose) = 1 := by
    rw [Matrix.mul_smul, hK, smul_smul, inv_mul_cancel₀ hq', one_smul]
  have h2 : ((q : ℚ)⁻¹ • K.transpose) * K = 1 := mul_eq_one_comm.mp h1
  have h3 : K.transpose * K = (q : ℚ) • (1 : Matrix (Fin q) (Fin q) ℚ) := by
    have h4 := congrArg (fun M => (q : ℚ) • M) h2
    simp only [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hq', one_smul] at h4
    exact h4
  ext a b
  have h := congrFun (congrFun h3 a) b
  have hmap : (K.transpose * K) a b = f ((H.transpose * H) a b) := by
    simp [K, Matrix.mul_apply, f]
  rw [hmap] at h
  have : ((H.transpose * H) a b : ℚ) = (((q : ℤ) • (1 : Matrix (Fin q) (Fin q) ℤ)) a b : ℚ) := by
    rw [show f ((H.transpose * H) a b) = ((H.transpose * H) a b : ℚ) from rfl] at h
    rw [h]
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  exact_mod_cast this

/-- Column orthogonality. -/
theorem IsRealHadamard.sum_col (hH : IsRealHadamard H) (a b : Fin q) :
    ∑ c, H c a * H c b = if a = b then (q : ℤ) else 0 := by
  have h := congrFun (congrFun hH.transpose_mul a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Row orthogonality. -/
theorem IsRealHadamard.sum_row (hH : IsRealHadamard H) (a b : Fin q) :
    ∑ c, H a c * H b c = if a = b then (q : ℤ) else 0 := by
  have h := congrFun (congrFun hH.mul_transpose a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem IsRealHadamard.mul_self (hH : IsRealHadamard H) (a b : Fin q) :
    H a b * H a b = 1 := by
  rcases hH.entry a b with h | h <;> rw [h] <;> norm_num

end SymPlGH.Paper.Example
