module

public import SymPlGH.Complexity.Structured.RationalKernelProjectionColumnProgram
public import SymPlGH.Complexity.Structured.RationalCupClearedRowsProgram

/-!
# Cup rows from supplied-inverse kernel projection columns

The program first prints all columns of `I - C Q A`, where `Q` is a
supplied square table, then prints and clears every ordered pairwise
cup row. The inverse property of `Q` is a separate finite hypothesis.
The matrix, selection, edge markers and triangle word are all physical
input, so the composed standard TM2 has a polynomial bit bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalKernelProjectionCupRowsProgram.Q := ratBitEncoding
open RationalKernelProjectionCupRowsProgram
abbrev RationalKernelProjectionCupRowsProgram.QL := listBitEncoding Q
abbrev RationalKernelProjectionCupRowsProgram.QLL := listBitEncoding QL
abbrev RationalKernelProjectionCupRowsProgram.N := natBitEncoding
abbrev RationalKernelProjectionCupRowsProgram.NL := listBitEncoding N
abbrev RationalKernelProjectionCupRowsProgram.U := listBitEncoding unitBitEncoding
abbrev RationalKernelProjectionCupRowsProgram.Matrices := prodBitEncoding QLL QLL
abbrev RationalKernelProjectionCupRowsProgram.FamilyData := prodBitEncoding Matrices NL
abbrev RationalKernelProjectionCupRowsProgram.FamilyInput := prodBitEncoding FamilyData U
abbrev RationalKernelProjectionCupRowsProgram.EdgePair := prodBitEncoding N N
abbrev RationalKernelProjectionCupRowsProgram.EdgePairs := listBitEncoding EdgePair
abbrev RationalKernelProjectionCupRowsProgram.Input := prodBitEncoding FamilyInput EdgePairs
abbrev RationalKernelProjectionCupRowsProgram.Cleared :=
  listBitEncoding
    (prodBitEncoding (listBitEncoding intBitEncoding)
      intBitEncoding)

/-- Print all ordered cup rows of the supplied-table projection
columns. -/
noncomputable def rationalKernelProjectionCupRowsProgram :
    Program ((((List (List ℚ) × List (List ℚ)) × List ℕ) ×
      List Unit) × List (ℕ × ℕ))
      (List (List ℚ)) Input QLL := by
  let family := rationalKernelProjectionColumnsProgram.comp
    (projectFirst FamilyInput EdgePairs)
  let triangles := projectSecond FamilyInput EdgePairs
  exact rationalCupRowsProgram.comp (family.fanout triangles)

/-- The program prints the cup rows of the kernel projection columns. -/
@[simp] theorem rationalKernelProjectionCupRowsProgram_run
    (rows inverse : List (List ℚ))
    (columns : List ℕ) (markers : List Unit)
    (triangles : List (ℕ × ℕ)) :
    rationalKernelProjectionCupRowsProgram.run
        ((((rows, inverse), columns), markers), triangles) =
      rationalCupRowsProgram.run
        (rationalKernelProjectionColumnsProgram.run
          (((rows, inverse), columns), markers), triangles) := by
  simp [rationalKernelProjectionCupRowsProgram]

/-- Clear the rational cup rows to integer equality rows with zero
right-hand sides. -/
noncomputable def rationalKernelProjectionCupClearedRowsProgram :
    Program ((((List (List ℚ) × List (List ℚ)) × List ℕ) ×
      List Unit) × List (ℕ × ℕ))
      (List (List ℤ × ℤ)) Input Cleared := by
  let family := rationalKernelProjectionColumnsProgram.comp
    (projectFirst FamilyInput EdgePairs)
  let triangles := projectSecond FamilyInput EdgePairs
  exact rationalCupClearedRowsProgram.comp (family.fanout triangles)

/-- The program prints the denominator-cleared cup rows of the kernel projection columns. -/
@[simp] theorem rationalKernelProjectionCupClearedRowsProgram_run
    (rows inverse : List (List ℚ))
    (columns : List ℕ) (markers : List Unit)
    (triangles : List (ℕ × ℕ)) :
    rationalKernelProjectionCupClearedRowsProgram.run
        ((((rows, inverse), columns), markers), triangles) =
      rationalCupClearedRowsProgram.run
        (rationalKernelProjectionColumnsProgram.run
          (((rows, inverse), columns), markers), triangles) := by
  simp [rationalKernelProjectionCupClearedRowsProgram]

end SymPlGH.Complexity.Structured
