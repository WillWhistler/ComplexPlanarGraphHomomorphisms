module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCappedMatrix

/-!
# Costed products of actual diagonal constraints

At a fixed cable width, a framed list of complete actual gadget codes
is folded by the capped standard TM2. Each semantic letter
may be an exactly routed constraint with an explicit projective scalar.
The resulting operator has the pointwise product table and the product
of those scalars. Semantic tables and equations are proof annotations;
the public machine reads only complete gadget codes and a unary cap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- Semantic certificate attached to a complete actual diagonal code.
Only `gadget` is passed to the public word-fold machine. -/
structure ActualDiagonalWordLetter
    (palette : Palette F d) (width : ℕ) where
  gadget : ActualPaletteFixedWidthOperator palette width
  scalar : F
  table : (Fin width → Domain d) → F
  matrix_eq : gadget.val.operatorMatrix = scalar • Matrix.diagonal table

/-- The scalar and pointwise table accumulated by a chronological
list of diagonal letters. -/
def diagonalWordScalar
    {palette : Palette F d} {width : ℕ}
    (initial : F)
    (letters : List (ActualDiagonalWordLetter palette width)) : F :=
  letters.foldl (fun scalar letter => letter.scalar * scalar) initial

/-- The table of a product of diagonal letters applied to an initial table. -/
def diagonalWordTable
    {palette : Palette F d} {width : ℕ}
    (initial : (Fin width → Domain d) → F)
    (letters : List (ActualDiagonalWordLetter palette width)) :
    (Fin width → Domain d) → F :=
  letters.foldl (fun table letter => fun assignment =>
    letter.table assignment * table assignment) initial

private theorem scalarDiagonal_mul
    {index : Type} [Fintype index] [DecidableEq index]
    (firstScalar secondScalar : F)
    (first second : index → F) :
    (firstScalar • Matrix.diagonal first) *
        (secondScalar • Matrix.diagonal second) =
      (firstScalar * secondScalar) •
        Matrix.diagonal (fun assignment =>
          first assignment * second assignment) := by
  rw [smul_mul_assoc, mul_smul_comm, Matrix.diagonal_mul_diagonal]
  simp only [smul_smul]

private theorem diagonal_word_matrix_fold
    {palette : Palette F d} {width : ℕ}
    (initial : Matrix (Fin width → Domain d)
      (Fin width → Domain d) F)
    (initialScalar : F)
    (initialTable : (Fin width → Domain d) → F)
    (hinitial : initial =
      initialScalar • Matrix.diagonal initialTable)
    (letters : List (ActualDiagonalWordLetter palette width)) :
    (letters.map (·.gadget)).foldl
      (fun matrix entry => entry.val.operatorMatrix * matrix) initial =
      diagonalWordScalar initialScalar letters •
        Matrix.diagonal (diagonalWordTable initialTable letters) := by
  induction letters generalizing initial initialScalar initialTable with
  | nil =>
      simpa [diagonalWordScalar, diagonalWordTable] using hinitial
  | cons letter rest ih =>
      have hnext : letter.gadget.val.operatorMatrix * initial =
          (letter.scalar * initialScalar) •
            Matrix.diagonal (fun assignment =>
              letter.table assignment * initialTable assignment) := by
        rw [letter.matrix_eq, hinitial]
        exact scalarDiagonal_mul letter.scalar initialScalar
          letter.table initialTable
      simpa only [List.map_cons, List.foldl_cons,
        diagonalWordScalar, diagonalWordTable] using
        ih (letter.gadget.val.operatorMatrix * initial)
          (letter.scalar * initialScalar)
          (fun assignment =>
            letter.table assignment * initialTable assignment) hnext

/-- The chronological matrix fold of diagonal actual letters is
diagonal, with exactly the product of their separately recorded
projective scalars. -/
theorem actualPaletteWordMatrix_diagonal
    {palette : Palette F d} {width : ℕ}
    (initial : ActualPaletteFixedWidthOperator palette width)
    (initialScalar : F)
    (initialTable : (Fin width → Domain d) → F)
    (hinitial : initial.val.operatorMatrix =
      initialScalar • Matrix.diagonal initialTable)
    (letters : List (ActualDiagonalWordLetter palette width)) :
    actualPaletteWordMatrix initial (letters.map (·.gadget)) =
      diagonalWordScalar initialScalar letters •
        Matrix.diagonal (diagonalWordTable initialTable letters) := by
  exact diagonal_word_matrix_fold initial.val.operatorMatrix initialScalar
    initialTable hinitial letters

/-- A standard TM2 folds a framed list of complete actual diagonal
codes at the fixed width. The cap is part of the public input in unary;
under the explicit true-prefix bound, no reset occurs and the result
has the exact product scalar and table. -/
theorem actualPaletteAnyWidthDiagonalWordCappedFoldProgram_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width cap : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (initialScalar : F)
    (initialTable : (Fin width → Domain d) → F)
    (hinitial : initial.val.operatorMatrix =
      initialScalar • Matrix.diagonal initialTable)
    (letters : List (ActualDiagonalWordLetter palette width))
    (hprefix : ∀ consumed remaining,
      (letters.map (·.gadget)).map
          ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth consumed) ≤ cap) :
    ∃ result : ActualPaletteFixedWidthOperator palette width,
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
          ((cap, initial.asAnyWidth),
            (letters.map (·.gadget)).map
              ActualPaletteFixedWidthOperator.asAnyWidth) =
        (cap, result.asAnyWidth) ∧
      result.val.operatorMatrix =
        diagonalWordScalar initialScalar letters •
          Matrix.diagonal (diagonalWordTable initialTable letters) := by
  obtain ⟨result, hrun, hmatrix⟩ :=
    actualPaletteAnyWidthWordCappedFoldProgram_matrix_of_prefixBound
      palette signatureEncoding width cap initial
      (letters.map (·.gadget)) hprefix
  exact ⟨result, hrun,
    hmatrix.trans (actualPaletteWordMatrix_diagonal initial
      initialScalar initialTable hinitial letters)⟩

end SymPlGH.Bridge
