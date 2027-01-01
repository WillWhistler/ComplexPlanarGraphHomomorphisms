module

public import SymPlGH.Core.Checkerboard.CheckerboardCompleteEncoder

/-!
# The reverse chart and the inverse passage

Restoring the two diagonal phases to the tensor product
of the Hadamard tables gives the source crossing. Its
unitarity gives the chart form of the whole opposite square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The source crossing is unitary in the original two-colour
basis, with no rank condition on the entrywise square. -/
theorem checkerboardSourceCrossing_unitary {K : Type*} [Field K] [StarRing K] [CharZero K]
    [Nonempty C] {H : Matrix C C K} (hadamard : H.IsHadamard) :
    (checkerboardSourceCrossing H)ᴴ * checkerboardSourceCrossing H = 1 ∧
      checkerboardSourceCrossing H * (checkerboardSourceCrossing H)ᴴ = 1 := by
  let L (p : C × C) := star (H p.1 p.2)
  let R (p : C × C) := star (H p.2 p.1)
  let F := H ⊗ₖ Hᵀ
  let U := Matrix.diagonal L * F * Matrix.diagonal R
  have left := (checkerboardHadamard_mul_phase (hadamard.kronecker hadamard.transpose).transpose L
    (fun p => Unitary.star_mem (hadamard.apply_mem p.1 p.2))).transpose
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose] at left
  have unit : U.IsHadamard :=
    checkerboardHadamard_mul_phase left R (fun p => Unitary.star_mem (hadamard.apply_mem p.2 p.1))
  have form : checkerboardSourceCrossing H = (Fintype.card C : K)⁻¹ • U := by
    ext ⟨x, z⟩ ⟨y, b⟩
    simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply, star_mul,
      star_star, U, L, R, F, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.kronecker_apply, Matrix.transpose_apply]
    ring
  have live : (Fintype.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have scale : (Fintype.card C : K)⁻¹ * ((Fintype.card C : K)⁻¹ *
      ((Fintype.card C : K) * (Fintype.card C : K))) = 1 := by
    let q : K := Fintype.card C
    change q⁻¹ * (q⁻¹ * (q * q)) = 1
    calc
      _ = (q⁻¹ * q) * (q⁻¹ * q) := by ring
      _ = _ := by rw [inv_mul_cancel₀ live, mul_one]
  constructor
  · simp only [form, Matrix.conjTranspose_smul, star_inv₀, star_natCast, Matrix.smul_mul,
      Matrix.mul_smul, unit.conjTranspose_mul, Fintype.card_prod, Nat.cast_mul, smul_smul,
      scale, one_smul]
  · simp only [form, Matrix.conjTranspose_smul, star_inv₀, star_natCast, Matrix.smul_mul,
      Matrix.mul_smul, unit.mul_conjTranspose, Fintype.card_prod, Nat.cast_mul, smul_smul,
      scale, one_smul]

variable {X Z : Type*} [Fintype X] [Fintype Z]

end SymPlGH.CopyPartition
