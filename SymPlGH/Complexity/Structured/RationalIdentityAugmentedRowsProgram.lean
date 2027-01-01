module

public import SymPlGH.Complexity.Structured.RationalCoboundaryRowsProgram
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid identity and augmented rational rows

Physical unit markers pay for every row and column of an identity
matrix. Appending these rows to a supplied matrix prepares all
right-hand sides for a simultaneous rational inverse computation.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalIdentityAugmentedRowsProgram.Q := ratBitEncoding
open RationalIdentityAugmentedRowsProgram
abbrev RationalIdentityAugmentedRowsProgram.QL := listBitEncoding Q
abbrev RationalIdentityAugmentedRowsProgram.QLL := listBitEncoding QL
abbrev RationalIdentityAugmentedRowsProgram.N := natBitEncoding
abbrev RationalIdentityAugmentedRowsProgram.NL := listBitEncoding N
abbrev RationalIdentityAugmentedRowsProgram.U := listBitEncoding unitBitEncoding
abbrev RationalIdentityAugmentedRowsProgram.Input := prodBitEncoding QLL U

/-- One identity-matrix entry. -/
noncomputable def rationalIdentityCellProgram :
    Program (ℕ × ℕ) ℚ (prodBitEncoding N N) Q :=
  rationalIndicatorProgram.comp equal

/-- The program prints the identity-matrix entry at `(row, column)`. -/
@[simp] theorem rationalIdentityCellProgram_run (row column : ℕ) :
    rationalIdentityCellProgram.run (row, column) =
      if row = column then 1 else 0 := by
  simp [rationalIdentityCellProgram]

/-- Print one identity row from physically supplied column indices. -/
noncomputable def rationalIdentityRowProgram :
    Program (ℕ × List ℕ) (List ℚ)
      (prodBitEncoding N NL) QL :=
  retainedWordRow rationalIdentityCellProgram

/-- The program prints row `i` of an identity matrix over the given columns. -/
@[simp] theorem rationalIdentityRowProgram_run
    (row : ℕ) (columns : List ℕ) :
    rationalIdentityRowProgram.run (row, columns) =
      columns.map fun column => if row = column then 1 else 0 := by
  simp [rationalIdentityRowProgram]

/-- Print an identity matrix from a physical square dimension frame. -/
noncomputable def rationalIdentityRowsProgram :
    Program (List Unit) (List (List ℚ)) U QLL := by
  let indices := unaryRange.comp
    (framedListLengthUnary unitBitEncoding)
  let row := rationalIdentityRowProgram.comp
    (swapProduct NL N)
  exact (retainedWordRow row).comp
    (indices.fanout indices)

/-- The program prints the `n × n` identity matrix for `n` markers. -/
@[simp] theorem rationalIdentityRowsProgram_run
    (markers : List Unit) :
    rationalIdentityRowsProgram.run markers =
      (List.range markers.length).map fun row =>
        (List.range markers.length).map fun column =>
          if row = column then 1 else 0 := by
  simp [rationalIdentityRowsProgram]

/-- Append the source-paid identity row to each supplied rational
row. If the row and marker counts differ, missing identity rows are
treated as empty; the program is total on all physical inputs. -/
noncomputable def rationalIdentityAugmentedRowsProgram :
    Program (List (List ℚ) × List Unit)
      (List (List ℚ)) Input QLL := by
  let rows := projectFirst QLL U
  let markers := projectSecond QLL U
  let identity := rationalIdentityRowsProgram.comp markers
  let pairs := (zipFramedListsWithDefault QL QL []).comp
    (rows.fanout identity)
  exact (mapFramedList (appendFramedList Q)).comp pairs

/-- The program appends to each row the identity row of the same index, reading missing ones as
    empty. -/
@[simp] theorem rationalIdentityAugmentedRowsProgram_run
    (rows : List (List ℚ)) (markers : List Unit) :
    rationalIdentityAugmentedRowsProgram.run (rows, markers) =
      (rows.mapIdx fun index row =>
        (row,
          (rationalIdentityRowsProgram.run markers)[index]?.getD [])).map
            fun entry => entry.1 ++ entry.2 := by
  simp [rationalIdentityAugmentedRowsProgram]

/-- For `n` rows and `n` markers, the program appends the rows of the `n × n` identity matrix to
    the rows. -/
theorem rationalIdentityAugmentedRowsProgram_run_eq_zip
    (rows : List (List ℚ)) (markers : List Unit)
    (hlength : rows.length = markers.length) :
    rationalIdentityAugmentedRowsProgram.run (rows, markers) =
      (rows.zip (rationalIdentityRowsProgram.run markers)).map
        fun entry => entry.1 ++ entry.2 := by
  simp only [rationalIdentityAugmentedRowsProgram,
    Program.comp_run, mapFramedList_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq]
  · rfl
  · simp [hlength]

end SymPlGH.Complexity.Structured
