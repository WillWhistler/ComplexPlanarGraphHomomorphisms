module

public import SymPlGH.Complexity.Structured.BooleanSquareSplitCorrectness
public import SymPlGH.Encoding.IndexRemovalCorrectness

/-!
# Reindexing a reconstructed physical square Boolean matrix

The row-major lists emitted by pivot packets agree with a `Fin`
matrix, and deleting the same pivot indices from rows and columns
agrees with the canonical order-preserving survivor equivalence.
These identities let local matrix formulas and symmetry proofs pass
through the physically costed shrink programs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Encoding
open SymPlGH.Encoding.IndexRemoval

/-- The row-major list of a cell function on `n × n` positions is the list matrix of that function. -/
theorem booleanRowMajor_eq_ofFn
    (n : ℕ) (cell : ℕ → ℕ → Bool) :
    (List.range n).map
      (fun i => (List.range n).map
        (fun j => cell i j)) =
      booleanMatrixOfFn
        (fun (i j : Fin n) => cell i.val j.val) := by
  apply List.ext_getElem
  · simp [booleanMatrixOfFn]
  · intro i hi hj
    apply List.ext_getElem
    · simp [booleanMatrixOfFn]
    · intro j hji hjj
      simp [booleanMatrixOfFn]

/-- Splitting the row-major list of cell values over all positions of a square matrix into rows
    gives the matrix of those cell values. -/
theorem booleanSquareSplitAllPositions_ofFn
    (matrix : BooleanMatrix)
    (cell : BooleanMatrixPosition → Bool) :
    (List.replicate matrix.length matrix.length).splitLengths
      ((booleanAllPositions matrix).map cell) =
        booleanMatrixOfFn
          (fun (i j : Fin matrix.length) =>
            cell (i.val, j.val)) := by
  rw [boolean_square_split_all_positions]
  exact booleanRowMajor_eq_ofFn matrix.length
    (fun i j => cell (i, j))

/-- Deleting one pivot row and column from a square list matrix agrees with reindexing the matrix
    along the canonical removal of that index. -/
theorem booleanSquareEraseOne_ofFn
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (pivot : Fin n) :
    ((booleanMatrixOfFn matrix).eraseIdx pivot.val).map
        (fun row => row.eraseIdx pivot.val) =
      booleanMatrixOfFn (fun i j =>
        matrix
          ((FinRemoval.removeOneEquivOfIndex
            pivot).symm i).val
          ((FinRemoval.removeOneEquivOfIndex
            pivot).symm j).val) := by
  unfold booleanMatrixOfFn
  change (eraseOne (List.ofFn
      (fun i => List.ofFn (matrix i))) pivot.val).map
        (fun row => row.eraseIdx pivot.val) = _
  rw [eraseOne_ofFn]
  simp only [List.map_ofFn]
  congr 1
  funext i
  change eraseOne (List.ofFn
      (matrix ((FinRemoval.removeOneEquivOfIndex
        pivot).symm i).val)) pivot.val = _
  rw [eraseOne_ofFn]

/-- Deleting two distinct pivot rows and the matching columns from a square list matrix agrees with
    reindexing the matrix along the canonical removal of those indices. -/
theorem booleanSquareEraseTwo_ofFn
    {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (first second : Fin n)
    (hdistinct : first ≠ second) :
    ((eraseTwo (booleanMatrixOfFn matrix)
        first.val second.val).map
        (fun row => eraseTwo row
          first.val second.val)) =
      booleanMatrixOfFn (fun i j =>
        matrix
          ((FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm i).val
          ((FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm j).val) := by
  unfold booleanMatrixOfFn
  rw [eraseTwo_ofFn (fun i => List.ofFn (matrix i))
    first second hdistinct]
  simp only [List.map_ofFn]
  congr 1
  funext i
  change eraseTwo (List.ofFn (matrix
    ((FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm i).val))
        first.val second.val = _
  rw [eraseTwo_ofFn (matrix
    ((FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm i).val)
    first second hdistinct]

end SymPlGH.Complexity.Structured
