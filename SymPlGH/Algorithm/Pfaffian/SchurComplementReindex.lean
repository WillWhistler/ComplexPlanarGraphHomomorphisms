module

public import SymPlGH.Algorithm.Pfaffian.SchurComplementAssociativity

/-!
# Reindexing the residual Schur block

An adaptive Pfaffian pivot swaps two residual indices before eliminating
them. Reindexing the residual block of a Schur complement agrees with
reindexing the residual rows and columns of the original block matrix.
The leading eliminated block and its inverse stay fixed.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- Keep the eliminated indices fixed while selecting residual indices
in a block matrix. -/
def residualIndexMap {ι κ μ : Type*}
    (select : μ → κ) : Sum ι μ → Sum ι κ :=
  Sum.map id select

/-- Selecting residual rows and columns of a block matrix acts only on
the corresponding three blocks. This gives explicit index maps back to
the original matrix after an adaptive residual permutation. -/
theorem fromBlocks_submatrix_residual
    {ι κ ξ μ ν K : Type*}
    (A : Matrix ι ι K)
    (B : Matrix ι ξ K)
    (C : Matrix κ ι K)
    (D : Matrix κ ξ K)
    (row : μ → κ) (column : ν → ξ) :
    (Matrix.fromBlocks A B C D).submatrix
        (residualIndexMap row)
        (residualIndexMap column) =
      Matrix.fromBlocks A
        (B.submatrix id column)
        (C.submatrix row id)
        (D.submatrix row column) := by
  ext i j
  cases i <;> cases j <;>
    simp [residualIndexMap, Matrix.fromBlocks,
      Matrix.submatrix_apply]

/-- Residual row and column permutations commute with taking a Schur
complement. The two equivalences may be different, which also makes this
usable for the bordered non-principal minors in the size invariant. -/
theorem schurComplement_submatrix_residual
    {ι κ ξ μ ν K : Type*}
    [Fintype ι] [Fintype κ]
    [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι ξ K)
    (C : Matrix κ ι K)
    (D : Matrix κ ξ K)
    (row : μ → κ) (column : ν → ξ) :
    (D - C * ⅟A * B).submatrix row column =
      D.submatrix row column -
        C.submatrix row (Equiv.refl ι) * ⅟A *
          B.submatrix (Equiv.refl ι) column := by
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply]

/-- The symmetric specialization used to move the next physical
first-row pivot into position within the uneliminated block. -/
theorem schurComplement_relabel_residual
    {ι κ K : Type*}
    [Fintype ι] [Fintype κ]
    [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) [Invertible A]
    (B : Matrix ι κ K)
    (C : Matrix κ ι K)
    (D : Matrix κ κ K)
    (σ : κ ≃ κ) :
    (D - C * ⅟A * B).submatrix σ σ =
      D.submatrix σ σ -
        C.submatrix σ (Equiv.refl ι) * ⅟A *
          B.submatrix (Equiv.refl ι) σ :=
  schurComplement_submatrix_residual
    A B C D σ σ

end SymPlGH.Algorithm.Pfaffian
