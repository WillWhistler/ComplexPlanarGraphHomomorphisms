module

public import SymPlGH.Problem.Odd.OddCharacterTable

/-!
# Unitarity of a universal star slice

Fixing the middle colour leaves two conjugated Hadamard matrices
with a diagonal matrix of unit phases between them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Matrix

variable {q : ℕ}

/-- The normalized star viewed as a matrix at a fixed middle colour. -/
def universalStarSlice (H : Matrix (Fin q) (Fin q) ℂ) (h : Fin q) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun a c => universalStar H a h c

/-- A star slice is the normalized conjugation of a diagonal of squared entries. -/
theorem universalStarSlice_eq_conj_diagonal (H : Matrix (Fin q) (Fin q) ℂ) (h : Fin q) :
    universalStarSlice H h =
      (q : ℂ)⁻¹ • (Hᴴᵀ * Matrix.diagonal (fun j => H h j ^ 2) * Hᴴ) := by
  ext a c
  simp only [universalStarSlice, universalStar, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.conjTranspose_apply]

/-- Every universal star slice of a Hadamard matrix is a coisometry. -/
theorem universalStarSlice_mul_conjTranspose (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (h : Fin q) :
    universalStarSlice H h * (universalStarSlice H h)ᴴ = 1 := by
  let A := Hᴴᵀ
  let B := Hᴴ
  let D := Matrix.diagonal (fun j => H h j ^ 2)
  have unit : ∀ j, H h j ^ 2 * star (H h j ^ 2) = 1 :=
    fun j => Unitary.mul_star_self_of_mem (pow_mem (hadamard.apply_mem h j) 2)
  have diag : D * Dᴴ = 1 := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_apply,
      unit, Matrix.diagonal_one]
  have GramA : A * Aᴴ = (q : ℂ) • 1 := by
    simpa only [A, Fintype.card_fin] using hadamard.conjTranspose.transpose.mul_conjTranspose
  have GramB : B * Bᴴ = (q : ℂ) • 1 := by
    simpa only [B, Fintype.card_fin] using hadamard.conjTranspose.mul_conjTranspose
  have Gram : (A * D * B) * (A * D * B)ᴴ = (q : ℂ) ^ 2 • 1 := by
    calc
      _ = (A * D * (B * Bᴴ)) * Dᴴ * Aᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [GramB, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_assoc A D Dᴴ, diag, Matrix.mul_one, GramA, smul_smul, pow_two]
  have scale : star ((q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
    simp only [Complex.star_def, map_inv₀, map_natCast]
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.isLt.pos.ne'
  rw [universalStarSlice_eq_conj_diagonal]
  change ((q : ℂ)⁻¹ • (A * D * B)) * ((q : ℂ)⁻¹ • (A * D * B))ᴴ = 1
  rw [Matrix.conjTranspose_smul, scale, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Gram, smul_smul,
    ← pow_two, ← mul_pow, inv_mul_cancel₀ qLive, one_pow, one_smul]

end SymPlGH.TwoSorted
