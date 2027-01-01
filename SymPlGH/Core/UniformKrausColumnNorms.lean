module

public import SymPlGH.Core.RotatedGramChannel
public import Mathlib.Tactic

/-!
# Norms of orthogonal columns in a flat Choi spectrum

An orthogonal Kraus column shares its squared norm with the
positive eigenvalue of the rotated Gram. Calibrating the
commutant expectation and the block-centre expectation gives
constant block size and multiplicity.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Read the common Gram eigenvalue in any occupied column.
A rectangular Choi factor need not have full row rank. -/
theorem diagonalColumnGram_eq_of_rangeProjection
    (F : Matrix I J ℂ) (values : J → ℂ) (columnGram : Fᴴ * F = Matrix.diagonal values)
    (Q : Matrix I I ℂ) (projection : IsIdempotentElem Q) (c : ℂ)
    (rowGram : F * Fᴴ = c • Q) (j : J) (live : values j ≠ 0) : values j = c := by
  have square : (F * Fᴴ) * (F * Fᴴ) = c • (F * Fᴴ) := by
    rw [rowGram,Matrix.smul_mul,Matrix.mul_smul,projection.eq]
  have powers : (Fᴴ * F)^3 = c • (Fᴴ * F)^2 := by
    calc
      _ = Fᴴ * ((F * Fᴴ) * (F * Fᴴ)) * F := by simp only [pow_succ,pow_zero,one_mul,Matrix.mul_assoc]
      _ = _ := by rw [square,Matrix.mul_smul,Matrix.smul_mul]; simp only [pow_two,Matrix.mul_assoc]
  have read := congrArg (fun M : Matrix J J ℂ => M j j) powers
  rw [columnGram,Matrix.diagonal_pow,Matrix.diagonal_pow,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,Pi.pow_apply,Pi.pow_apply,pow_succ] at read
  exact mul_right_cancel₀ (pow_ne_zero _ live) (by simpa only [mul_comm (values j)] using read)

variable {A : Type*} (d m : A → ℕ)

/-- Equal nonzero Choi eigenvalues in the two conditional
expectations determine both integers, block size and multiplicity. -/
theorem splitBlockSizeMultiplicity_equal
    (d_pos : ∀ a, 0 < d a) (m_pos : ∀ a, 0 < m a)
    {a b : A}
    (commutant : (d a : ℂ) / (m a : ℂ) = (d b : ℂ) / (m b : ℂ))
    (centre : ((d a : ℂ) * (m a : ℂ))⁻¹ = ((d b : ℂ) * (m b : ℂ))⁻¹) :
    d a = d b ∧ m a = m b := by
  have da : (d a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos a).ne'
  have db : (d b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos b).ne'
  have ma : (m a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m_pos a).ne'
  have mb : (m b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m_pos b).ne'
  have product := inv_injective centre
  have square : (d a : ℂ)^2 = (d b : ℂ)^2 := by
    calc
      _ = ((d a : ℂ) / (m a : ℂ)) * ((d a : ℂ) * (m a : ℂ)) := by field_simp
      _ = ((d b : ℂ) / (m b : ℂ)) * ((d b : ℂ) * (m b : ℂ)) := by rw [commutant,product]
      _ = _ := by field_simp
  have natSquare : (d a)^2 = (d b)^2 := by exact_mod_cast square
  have same := (pow_left_inj₀ (Nat.zero_le (d a)) (Nat.zero_le (d b)) (by decide : (2 : ℕ) ≠ 0)).mp natSquare
  have productNat : d a * m a = d b * m b := by exact_mod_cast product
  rw [← same] at productNat
  exact ⟨same,Nat.eq_of_mul_eq_mul_left (d_pos a) productNat⟩

end SymPlGH
