module

public import SymPlGH.Complexity.Structured.BooleanAlternatingCandidateList
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Clearing the diagonal of a framed Boolean matrix

Every row and column is physically numbered by the source-paid list
enumerator. A fixed Boolean gate replaces precisely the diagonal
cell by false. This produces the mod-two loop-free adjacency matrix
from the already printed incidence-product rows.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

noncomputable section

abbrev BooleanClearDiagonalProgram.N := natBitEncoding
open BooleanClearDiagonalProgram
abbrev BooleanClearDiagonalProgram.B := boolBitEncoding
abbrev BooleanClearDiagonalProgram.R := listBitEncoding B
abbrev BooleanClearDiagonalProgram.M := booleanMatrixEncoding

/-- Clear every cell whose numeric row and column indices agree. -/
def booleanClearDiagonal (matrix : BooleanMatrix) : BooleanMatrix :=
  matrix.mapIdx fun rowIndex row =>
    row.mapIdx fun colIndex bit =>
      if rowIndex = colIndex then false else bit

noncomputable def clearDiagonalEntryProgram :
    Program (ℕ × (ℕ × Bool)) Bool
      (prodBitEncoding N (prodBitEncoding N B)) B := by
  let J := prodBitEncoding N B
  let I := prodBitEncoding N J
  let row : Program (ℕ × (ℕ × Bool)) ℕ I N :=
    projectFirst N J
  let numbered : Program (ℕ × (ℕ × Bool)) (ℕ × Bool) I J :=
    projectSecond N J
  let column : Program (ℕ × (ℕ × Bool)) ℕ I N :=
    (projectFirst N B).comp numbered
  let bit : Program (ℕ × (ℕ × Bool)) Bool I B :=
    (projectSecond N B).comp numbered
  let diagonal := equal.comp (row.fanout column)
  let select := ofFiniteDomain
    (prodBitEncoding B B) B
    (fun value : Bool × Bool => if value.1 then false else value.2)
  exact (select.comp (diagonal.fanout bit)).transport
    (fun input => if input.1 = input.2.1 then false else input.2.2)
    (by intro input; simp [row, numbered, column, bit, diagonal, select])

@[simp] theorem clearDiagonalEntryProgram_run
    (row column : ℕ) (bit : Bool) :
    clearDiagonalEntryProgram.run (row, (column, bit)) =
      if row = column then false else bit := rfl

noncomputable def clearDiagonalRowProgram :
    Program (ℕ × List Bool) (List Bool)
      (prodBitEncoding N R) R := by
  let I := prodBitEncoding N R
  let rowIndex : Program (ℕ × List Bool) ℕ I N :=
    projectFirst N R
  let sourceRow : Program (ℕ × List Bool) (List Bool) I R :=
    projectSecond N R
  let numbered := (enumerateFramedList B).comp sourceRow
  exact ((retainedWordRow clearDiagonalEntryProgram).comp
    (rowIndex.fanout numbered)).transport
      (fun input => input.2.mapIdx fun column bit =>
        if input.1 = column then false else bit)
      (by
        intro input
        simp [numbered, sourceRow, rowIndex,
          List.mapIdx_eq_ofFn]
        funext i
        simp)

@[simp] theorem clearDiagonalRowProgram_run
    (index : ℕ) (row : List Bool) :
    clearDiagonalRowProgram.run (index, row) =
      row.mapIdx fun column bit =>
        if index = column then false else bit := rfl

/-- Uniform standard-TM2 program for clearing a variable-size
framed Boolean matrix diagonal. -/
noncomputable def booleanClearDiagonalProgram :
    Program BooleanMatrix BooleanMatrix M M := by
  exact ((mapFramedList clearDiagonalRowProgram).comp
    (enumerateFramedList R)).transport
      booleanClearDiagonal
      (by
        intro matrix
        simp [booleanClearDiagonal, List.mapIdx_eq_ofFn]
        funext i
        simp [List.mapIdx_eq_ofFn])

/-- The diagonal-clearing program computes `booleanClearDiagonal`, setting every diagonal entry to
    false. -/
@[simp] theorem booleanClearDiagonalProgram_run
    (matrix : BooleanMatrix) :
    booleanClearDiagonalProgram.run matrix =
      booleanClearDiagonal matrix := rfl

end
end SymPlGH.Complexity.Structured
