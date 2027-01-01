module

public import SymPlGH.Paper.Section15PiecesPassages1572
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# The block criterion for a lift through a carrier
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Passing the strand through an operator placed after a carrier is equivalent to
commuting with each block of the successive passage through the code and the strand. -/
theorem chart_after_iff {k : ℕ} {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    (P : Matrix (Z × Fin k) (Fin k × Z) ℂ) (V : Matrix (Y × Z) (Z × Y) ℂ)
    (G : Matrix (Fin k × Y) (Fin k × Y) ℂ) (hp : Pᴴ * P = 1) (hp' : P * Pᴴ = 1) :
    liftStrandPass (k := k) V * afterCarrier P G =
      (G ⊗ₖ (1 : Matrix Z Z ℂ)) * liftStrandPass (k := k) V ↔
    ∀ a b, passageBlock (successiveCarrierPassage Pᴴ V) a b * G =
      G * passageBlock (successiveCarrierPassage Pᴴ V) a b := by
  let L := liftStrandPass (k := k) V
  let C := P ⊗ₖ (1 : Matrix Y Y ℂ)
  let D := Pᴴ ⊗ₖ (1 : Matrix Y Y ℂ)
  let e := Equiv.prodAssoc Z (Fin k) Y
  let A := ((1 : Matrix Z Z ℂ) ⊗ₖ G).submatrix e e
  let B := G ⊗ₖ (1 : Matrix Z Z ℂ)
  let R := successiveCarrierPassage Pᴴ V
  have hCD : C * D = 1 := by
    unfold C D
    rw [← Matrix.mul_kronecker_mul, hp', Matrix.one_mul, Matrix.one_kronecker_one]
  have hDC : D * C = 1 := by
    unfold C D
    rw [← Matrix.mul_kronecker_mul, hp, Matrix.one_mul, Matrix.one_kronecker_one]
  have cancel : L * (D * A * C) = B * L ↔ L * D * A = B * (L * D) := by
    constructor
    · intro h
      simpa only [Matrix.mul_assoc, hCD, Matrix.mul_one] using congrArg (· * D) h
    · intro h
      simpa only [Matrix.mul_assoc, hDC, Matrix.mul_one] using congrArg (· * C) h
  have pass : L * D = R.submatrix id e := by
    ext ⟨⟨i, x⟩, a⟩ ⟨⟨b, j⟩, y⟩
    simp [L, D, R, e, liftStrandPass, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.one_apply, successiveCarrierPassage_apply, ite_mul, mul_ite, mul_comm]
  have input : L * D * A = (R * ((1 : Matrix Z Z ℂ) ⊗ₖ G)).submatrix id e := by
    rw [pass]
    exact Matrix.submatrix_mul_equiv R _ id e e
  have output : B * (L * D) = (B * R).submatrix id e := by
    rw [pass]
    exact (Matrix.submatrix_mul B R id id e Function.bijective_id).symm
  change L * (D * A * C) = B * L ↔ ∀ a b, passageBlock R a b * G = G * passageBlock R a b
  rw [cancel, input, output, ← matrixCarrierNaturality_iff_block R R G]
  exact (Matrix.submatrix_injective Function.surjective_id e.surjective).eq_iff

end SymPlGH.Paper.Section15Steps
