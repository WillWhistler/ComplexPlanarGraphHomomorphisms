module

public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.RationalListSum

/-!
# Source-paid rational augmented rows

Each coefficient row is paired with the right-hand side in the same
position, then the scalar is appended as the last column. The row
list supplies the output positions; the default applies only if the
input lists have different lengths.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalAugmentedRowsProgram.Q := ratBitEncoding
open RationalAugmentedRowsProgram
abbrev RationalAugmentedRowsProgram.QL := listBitEncoding Q
abbrev RationalAugmentedRowsProgram.QLL := listBitEncoding QL
abbrev RationalAugmentedRowsProgram.Input := prodBitEncoding QLL QL

/-- Print the augmented rows of a supplied rational equality system. -/
noncomputable def rationalAugmentedRowsProgram :
    Program (List (List ℚ) × List ℚ) (List (List ℚ))
      Input QLL :=
  (mapFramedList (appendSingletonFramedList Q)).comp
    (zipFramedListsWithDefault QL Q 0)

/-- The program appends to each row its right-hand side, reading missing ones as zero. -/
@[simp] theorem rationalAugmentedRowsProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ) :
    rationalAugmentedRowsProgram.run (rows, rhs) =
      (rows.mapIdx fun index row =>
        (row, rhs[index]?.getD 0)).map
          (fun entry => entry.1 ++ [entry.2]) := by
  simp [rationalAugmentedRowsProgram]

/-- For equally many rows and right-hand sides, the program appends each right-hand side to its
    row. -/
theorem rationalAugmentedRowsProgram_run_eq_zip
    (rows : List (List ℚ)) (rhs : List ℚ)
    (hlength : rows.length = rhs.length) :
    rationalAugmentedRowsProgram.run (rows, rhs) =
      (rows.zip rhs).map fun entry => entry.1 ++ [entry.2] := by
  simp only [rationalAugmentedRowsProgram, Program.comp_run,
    mapFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    QL Q 0 rows rhs hlength]
  simp

end SymPlGH.Complexity.Structured
