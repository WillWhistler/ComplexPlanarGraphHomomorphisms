module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceOracle
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Inverse transport of a full printed row list

The numeric swap list is retained once while the standard-TM2 inverse
row client is applied to every framed row. This prints all class
anchors back in their original coordinate order.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev Row_caiChenClassLabelSequenceInverseRows (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenClassLabelSequenceInverseRows (d : ℕ) := listBitEncoding (Row_caiChenClassLabelSequenceInverseRows d)
abbrev Pair_caiChenClassLabelSequenceInverseRows :=
  prodBitEncoding natBitEncoding natBitEncoding
abbrev CaiChenClassLabelSequenceInverseRows.Pairs := listBitEncoding Pair_caiChenClassLabelSequenceInverseRows
open CaiChenClassLabelSequenceInverseRows

/-- A standard-TM2 map of the physical inverse swap client over all
printed rows, retaining the numeric swap list across queries. -/
noncomputable def numericInverseSwapSequenceRowsProgram
    (d : ℕ) (default : Fin d) :
    Program
      (List (ℕ × ℕ) × List (List (Fin d)))
      (List (List (Fin d)))
      (prodBitEncoding Pairs (Rows_caiChenClassLabelSequenceInverseRows d)) (Rows_caiChenClassLabelSequenceInverseRows d) := by
  let client : Program
      (List (ℕ × ℕ) × List (Fin d))
      (List (Fin d))
      (prodBitEncoding Pairs (Row_caiChenClassLabelSequenceInverseRows d)) (Row_caiChenClassLabelSequenceInverseRows d) :=
    (numericInverseSwapSequenceRowProgram d default).comp
      (swapProduct Pairs (Row_caiChenClassLabelSequenceInverseRows d))
  exact retainedWordRow client

/-- The inverse swap program transports a list of rows back along a sequence of swaps. -/
@[simp] theorem numericInverseSwapSequenceRowsProgram_run
    (d : ℕ) (default : Fin d)
    (positions : List (ℕ × ℕ))
    (rows : List (List (Fin d))) :
    (numericInverseSwapSequenceRowsProgram d default).run
        (positions, rows) =
      rows.map fun row =>
        numericSwapSequenceRow default row positions.reverse := by
  simp [numericInverseSwapSequenceRowsProgram]

end SymPlGH.Problem.CaiChen
