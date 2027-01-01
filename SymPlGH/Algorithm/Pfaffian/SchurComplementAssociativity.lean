module

public import SymPlGH.Algorithm.Pfaffian.SchurComplementMinor
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic

/-!
# Associativity of two Schur eliminations

This is the algebraic core for relating a repeated Pfaffian pivot to
minors of its original matrix. Eliminating an invertible leading block
and then an invertible leading block of its Schur complement gives the
same residual matrix as eliminating their combined block at once.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- Taking Schur complements in two stages agrees with taking the Schur complement of the combined
    block. -/
theorem schurComplement_twoStage
    {ι κ μ K : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ]
    [Field K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι κ K) (C : Matrix ι μ K)
    (D : Matrix κ ι K) (E : Matrix κ κ K)
    (F : Matrix κ μ K)
    (G : Matrix μ ι K) (H : Matrix μ κ K)
    (J : Matrix μ μ K)
    [Invertible (E - D * ⅟A * B)]
    [Invertible (Matrix.fromBlocks A B D E)] :
    (J - G * ⅟A * C) -
      (H - G * ⅟A * B) *
        ⅟(E - D * ⅟A * B) *
          (F - D * ⅟A * C) =
      J - (Matrix.fromCols G H) *
        ⅟(Matrix.fromBlocks A B D E) *
          (Matrix.fromRows C F) := by
  rw [Matrix.invOf_fromBlocks₁₁_eq]
  rw [Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, sub_eq_add_neg]
  abel

end SymPlGH.Algorithm.Pfaffian
