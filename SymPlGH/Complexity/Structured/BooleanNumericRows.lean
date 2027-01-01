module

public import SymPlGH.Complexity.Structured.FramedListMap
public import Mathlib.Tactic

/-!
# Boolean matrix rows as numeric zero-one rows

The finite-domain Boolean cell conversion and two framed list maps
produce a polynomial-time numeric matrix with the same row and column
order. Each false becomes zero and each true becomes one.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured
open SymPlGH
abbrev BooleanNumericRows.B := boolBitEncoding
open BooleanNumericRows
abbrev BooleanNumericRows.N := natBitEncoding
abbrev BooleanNumericRows.BL := listBitEncoding B
abbrev BooleanNumericRows.NL := listBitEncoding N
abbrev BooleanNumericRows.BLL := listBitEncoding BL
abbrev BooleanNumericRows.NLL := listBitEncoding NL

/-- Convert one Boolean bit to zero or one with a finite lookup. -/
noncomputable def boolToNatProgram : Program Bool ℕ B N :=
  ofFiniteDomain B N Bool.toNat

/-- The program sends a Boolean to zero or one. -/
@[simp] theorem boolToNatProgram_run (bit : Bool) :
    boolToNatProgram.run bit = bit.toNat := rfl

/-- Convert every cell of a framed Boolean matrix to a numeric cell. -/
noncomputable def boolRowsToNatProgram :
    Program (List (List Bool)) (List (List ℕ)) BLL NLL :=
  mapFramedList (mapFramedList boolToNatProgram)

/-- The program converts every Boolean entry of a matrix to zero or one. -/
@[simp] theorem boolRowsToNatProgram_run
    (rows : List (List Bool)) :
    boolRowsToNatProgram.run rows =
      rows.map (fun row => row.map Bool.toNat) := by
  simp [boolRowsToNatProgram]

end SymPlGH.Complexity.Structured
