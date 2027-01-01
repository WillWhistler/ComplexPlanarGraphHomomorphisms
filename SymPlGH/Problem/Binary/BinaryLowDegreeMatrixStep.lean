module

public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FinitePiSet
public import SymPlGH.Complexity.Structured.FinitePiPermutation

/-!
# A paid two-colour transfer multiplication step

The two-by-two table is a fixed nested finite-Pi word. Each output
entry is two exact-field products and one sum. This module pays for one
transfer step independently of the traversal and intermediate-size
bound needed for a variable-length path or cycle.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev BinaryLowDegreeMatrixStep.FieldBits {d : ℕ}
    (P : SymPlGH.Statement.Presentation d) :=
  P.bitEncoding
open BinaryLowDegreeMatrixStep

/-- The fixed four-entry matrix word, ordered by row then column. -/
noncomputable abbrev binaryTransferMatrixBits
    {d : ℕ} (P : SymPlGH.Statement.Presentation d) :
    SymPlGH.BitEncoding (Matrix (Fin 2) (Fin 2) P.K) :=
  homogeneousFinitePiEncoding
    (homogeneousFinitePiEncoding (FieldBits P) 2) 2

noncomputable def binaryTransferCell
    {d : ℕ} (P : SymPlGH.Statement.Presentation d) (which : Bool)
    (row column : Fin 2) :
    SymPlGH.Complexity.Structured.Program
      (Matrix (Fin 2) (Fin 2) P.K × Matrix (Fin 2) (Fin 2) P.K)
      P.K
      (SymPlGH.prodBitEncoding
        (binaryTransferMatrixBits P) (binaryTransferMatrixBits P))
      (FieldBits P) := by
  let matrixBits := binaryTransferMatrixBits P
  let rowBits := homogeneousFinitePiEncoding (FieldBits P) 2
  let inputBits := SymPlGH.prodBitEncoding matrixBits matrixBits
  let selected : SymPlGH.Complexity.Structured.Program _ _
      inputBits matrixBits :=
    if which then projectSecond matrixBits matrixBits
    else projectFirst matrixBits matrixBits
  exact (finitePiGet (fun _ : Fin 2 => FieldBits P) column).comp
    ((finitePiGet (fun _ : Fin 2 => rowBits) row).comp selected)

@[simp] theorem binaryTransferCell_run
    {d : ℕ} (P : SymPlGH.Statement.Presentation d) (which : Bool)
    (row column : Fin 2)
    (A B : Matrix (Fin 2) (Fin 2) P.K) :
    (binaryTransferCell P which row column).run (A, B) =
      (if which then B else A) row column := by
  cases which <;> rfl

/-- A standard-TM2 program for one four-entry transfer matrix
product. It uses only fixed-index table reads, fixed-index table
writes, and the checked exact-field arithmetic programs. -/
noncomputable def binaryTransferMatrixMulProgram
    {d : ℕ} (P : SymPlGH.Statement.Presentation d) :
    SymPlGH.Complexity.Structured.Program
      (Matrix (Fin 2) (Fin 2) P.K × Matrix (Fin 2) (Fin 2) P.K)
      (Matrix (Fin 2) (Fin 2) P.K)
      (SymPlGH.prodBitEncoding
        (binaryTransferMatrixBits P) (binaryTransferMatrixBits P))
      (binaryTransferMatrixBits P) := by
  let matrixBits := binaryTransferMatrixBits P
  let rowBits := homogeneousFinitePiEncoding (FieldBits P) 2
  let inputBits := SymPlGH.prodBitEncoding matrixBits matrixBits
  let cell : (i j : Fin 2) →
      SymPlGH.Complexity.Structured.Program _ _
        inputBits (FieldBits P) := fun i j => by
    let first := P.multiplicationProgram.comp
      ((binaryTransferCell P false i 0).fanout
        (binaryTransferCell P true 0 j))
    let second := P.multiplicationProgram.comp
      ((binaryTransferCell P false i 1).fanout
        (binaryTransferCell P true 1 j))
    exact P.additionProgram.comp (first.fanout second)
  let zeroRow : SymPlGH.Complexity.Structured.Program _ _
      inputBits rowBits :=
    constant inputBits rowBits (fun _ : Fin 2 => (0 : P.K))
  let row : Fin 2 → SymPlGH.Complexity.Structured.Program _ _
      inputBits rowBits := fun i => by
    let first :=
      (finitePiSet (fun _ : Fin 2 => FieldBits P) 0).comp
        (zeroRow.fanout (cell i 0))
    exact (finitePiSet (fun _ : Fin 2 => FieldBits P) 1).comp
      (first.fanout (cell i 1))
  let zeroMatrix : SymPlGH.Complexity.Structured.Program _ _
      inputBits matrixBits :=
    constant inputBits matrixBits
      (fun _ _ => (0 : P.K))
  let first := (finitePiSet (fun _ : Fin 2 => rowBits) 0).comp
    (zeroMatrix.fanout (row 0))
  let second := (finitePiSet (fun _ : Fin 2 => rowBits) 1).comp
    (first.fanout (row 1))
  exact second.transport (fun pair => pair.1 * pair.2) (by
    intro pair
    rcases pair with ⟨A, B⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [second, first, row, cell, zeroMatrix, zeroRow,
        Matrix.mul_apply, Fin.sum_univ_two,
        binaryTransferCell_run] <;> rfl)

/-- Running `binaryTransferMatrixMulProgram` on `(A, B)` returns `A * B`. -/
@[simp] theorem binaryTransferMatrixMulProgram_run
    {d : ℕ} (P : SymPlGH.Statement.Presentation d)
    (A B : Matrix (Fin 2) (Fin 2) P.K) :
    (binaryTransferMatrixMulProgram P).run (A, B) = A * B := rfl

end SymPlGH.GHStatement
