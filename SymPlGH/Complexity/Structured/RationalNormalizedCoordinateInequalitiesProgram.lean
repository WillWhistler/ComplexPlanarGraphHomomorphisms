module

public import SymPlGH.Complexity.Structured.RationalNormalizedEqualityInequalitiesProgram
public import SymPlGH.Complexity.Structured.RationalIdentityAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.IntegerArithmetic
public import SymPlGH.Complexity.Structured.FramedListAttachRetained

/-!
# Relaxed nonnegative-coordinate inequalities

Physical column-marker frames pay for every entry of the negative
identity matrix. Each row receives the supplied rational tolerance as
its right-hand side.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedCoordinateInequalitiesProgram.Q := ratBitEncoding
open RationalNormalizedCoordinateInequalitiesProgram
abbrev RationalNormalizedCoordinateInequalitiesProgram.I := intBitEncoding
abbrev RationalNormalizedCoordinateInequalitiesProgram.IL := listBitEncoding I
abbrev ILL := listBitEncoding IL
abbrev RationalNormalizedCoordinateInequalitiesProgram.N := natBitEncoding
abbrev RationalNormalizedCoordinateInequalitiesProgram.NL := listBitEncoding N
abbrev RationalNormalizedCoordinateInequalitiesProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedCoordinateInequalitiesProgram.Row := prodBitEncoding IL Q
abbrev RationalNormalizedCoordinateInequalitiesProgram.Input := prodBitEncoding UL Q

/-- A Boolean equality bit as an integer. -/
noncomputable def integerIndicatorProgram :
    Program Bool ℤ boolBitEncoding I :=
  ofFiniteDomain boolBitEncoding I
    (fun bit => if bit then 1 else 0)

/-- The program sends a Boolean to the integer one or zero. -/
@[simp] theorem integerIndicatorProgram_run (bit : Bool) :
    integerIndicatorProgram.run bit = if bit then 1 else 0 := rfl

/-- One entry of the negative identity matrix. -/
noncomputable def integerNegativeIdentityCellProgram :
    Program (ℕ × ℕ) ℤ (prodBitEncoding N N) I :=
  integerNegation.comp (integerIndicatorProgram.comp equal)

/-- The program prints the entry of `-I` at `(row, column)`. -/
@[simp] theorem integerNegativeIdentityCellProgram_run
    (row column : ℕ) :
    integerNegativeIdentityCellProgram.run (row, column) =
      if row = column then -1 else 0 := by
  by_cases h : row = column <;>
    simp [integerNegativeIdentityCellProgram, h]

/-- Print every negative identity row from the actual marker count. -/
noncomputable def integerNegativeIdentityRowsProgram :
    Program (List Unit) (List (List ℤ)) UL ILL := by
  let indices := unaryRange.comp
    (framedListLengthUnary unitBitEncoding)
  let row := (retainedWordRow integerNegativeIdentityCellProgram).comp
    (swapProduct NL N)
  exact (retainedWordRow row).comp
    (indices.fanout indices)

/-- The program prints the matrix `-I` with one row per marker. -/
@[simp] theorem integerNegativeIdentityRowsProgram_run
    (markers : List Unit) :
    integerNegativeIdentityRowsProgram.run markers =
      (List.range markers.length).map fun row =>
        (List.range markers.length).map fun column =>
          if row = column then (-1 : ℤ) else 0 := by
  simp [integerNegativeIdentityRowsProgram]

/-- Print all relaxed inequalities `-x_j ≤ epsilon`, using the physical
column frames to determine both the number and width of rows. -/
noncomputable def rationalNormalizedCoordinateInequalitiesProgram :
    Program (List Unit × ℚ) (List (List ℤ × ℚ))
      Input (listBitEncoding Row) := by
  let markers := projectFirst UL Q
  let epsilon := projectSecond UL Q
  let coefficients := integerNegativeIdentityRowsProgram.comp markers
  exact (attachRetainedToFramedList IL Q).comp
    (coefficients.fanout epsilon)

/-- The program prints the relaxed nonnegativity inequalities `-xᵢ ≤ ε`, one per column. -/
@[simp] theorem rationalNormalizedCoordinateInequalitiesProgram_run
    (markers : List Unit) (epsilon : ℚ) :
    rationalNormalizedCoordinateInequalitiesProgram.run
        (markers, epsilon) =
      ((List.range markers.length).map fun row =>
        (List.range markers.length).map fun column =>
          if row = column then (-1 : ℤ) else 0).map
            fun coefficients => (coefficients, epsilon) := by
  simp [rationalNormalizedCoordinateInequalitiesProgram]

end SymPlGH.Complexity.Structured
