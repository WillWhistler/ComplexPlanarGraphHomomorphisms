module

public import SymPlGH.Complexity.Structured.RationalCupRowsProgram
public import SymPlGH.Complexity.Structured.RationalRowClearedCoefficientProgram
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid integer cup rows

The input supplies a framed cocycle-basis table and the ordered
`(01,12)` edge indices of each triangle. The program prints one
integer equality row for every ordered basis pair. Each rational
cup row has right-hand side zero and is cleared with its own positive
common denominator.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalCupClearedRowsProgram.Q := ratBitEncoding
open RationalCupClearedRowsProgram
abbrev RationalCupClearedRowsProgram.QL := listBitEncoding Q
abbrev RationalCupClearedRowsProgram.QLL := listBitEncoding QL
abbrev RationalCupClearedRowsProgram.N := natBitEncoding
abbrev RationalCupClearedRowsProgram.EdgePair := prodBitEncoding N N
abbrev RationalCupClearedRowsProgram.EdgePairs := listBitEncoding EdgePair
abbrev RationalCupClearedRowsProgram.Input := prodBitEncoding QLL EdgePairs
abbrev RationalCupClearedRowsProgram.Output :=
  listBitEncoding
    (prodBitEncoding (listBitEncoding intBitEncoding)
      intBitEncoding)

/-- Print the cleared integer equations of every supplied cup row.
The source pays for the basis vectors and triangle index frames. -/
noncomputable def rationalCupClearedRowsProgram :
    Program (List (List ℚ) × List (ℕ × ℕ))
      (List (List ℤ × ℤ)) Input Output := by
  let withZero : Program (List ℚ) (List ℚ × ℚ)
      QL (prodBitEncoding QL Q) :=
    (Program.identity QL).fanout (constant QL Q 0)
  exact rationalMatrixClearingProgram.comp
    ((mapFramedList withZero).comp rationalCupRowsProgram)

/-- The program clears denominators in every rational cup row of the basis. -/
@[simp] theorem rationalCupClearedRowsProgram_run
    (basis : List (List ℚ)) (triangles : List (ℕ × ℕ)) :
    rationalCupClearedRowsProgram.run (basis, triangles) =
      ((rationalCupRowsProgram.run (basis, triangles)).map
        fun coefficients => rationalListClearedRowProgram.run
          (coefficients, 0)) := by
  simp [rationalCupClearedRowsProgram]

end SymPlGH.Complexity.Structured
