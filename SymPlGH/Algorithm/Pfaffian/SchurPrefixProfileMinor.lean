module

public import SymPlGH.Algorithm.Pfaffian.SchurPrefixProfileStep
public import SymPlGH.Algorithm.Pfaffian.SchurComplementMinor

/-!
# Every current Schur entry is a quotient of original minors

The fixed-original profile supplies one invertible eliminated block.
The bordered Schur determinant formula then identifies each current
matrix entry with two square determinants selected directly from the
original matrix. This is the algebraic link needed for a uniform
intermediate bit-size bound.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Matrix

/-- Each entry of the current matrix of a Schur profile is a quotient of determinants of
    submatrices of the reordered original matrix: the minor bordered by that row and column over
    the leading minor. -/
theorem PfaffianSchurProfile.current_entry_eq_originalMinors
    {K : Type*} [Field K]
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) K}
    {current : Matrix (Fin (2 * m))
      (Fin (2 * m)) K}
    (profile : PfaffianSchurProfile N k m
      original current)
    (row column : Fin (2 * m)) :
    current row column =
      (original.submatrix
        (profile.order ∘
          borderedRowSelector row)
        (profile.order ∘
          borderedColumnSelector column)).det /
      (original.submatrix
        (profile.order ∘ Sum.inl)
        (profile.order ∘ Sum.inl)).det := by
  let O := original.submatrix
    profile.order profile.order
  let A := O.toBlocks₁₁
  let B := O.toBlocks₁₂
  let C := O.toBlocks₂₁
  let D := O.toBlocks₂₂
  letI : Invertible A :=
    profile.prefixInvertible
  have hcurrent :
      current = D - C * ⅟A * B :=
    profile.current_eq
  have hblocks :
      Matrix.fromBlocks A B C D = O :=
    Matrix.fromBlocks_toBlocks O
  rw [congrArg (fun M : Matrix
      (Fin (2 * m)) (Fin (2 * m)) K =>
      M row column) hcurrent]
  rw [schurComplementEntry_eq_twoSubmatrixDets_div
    A B C D row column]
  rw [hblocks]
  simp only [O, Matrix.submatrix_submatrix]

end SymPlGH.Algorithm.Pfaffian
