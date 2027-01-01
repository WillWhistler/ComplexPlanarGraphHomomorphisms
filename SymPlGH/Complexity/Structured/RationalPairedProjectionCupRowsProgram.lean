module

public import SymPlGH.Complexity.Structured.RationalPairedPivotSelectedCoefficientRowsProgram
public import SymPlGH.Complexity.Structured.RationalKernelProjectionCupRowsProgram

/-!
# Cup rows from paired-pivot selected source rows

The standard TM2 extracts a full-width, kernel-preserving row table
and selected coefficient columns from the paired pivot transcript,
then prints cleared pairwise cup rows using a separately supplied
inverse table. The inverse table remains a visible physical input.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalPairedProjectionCupRowsProgram.Q := ratBitEncoding
open RationalPairedProjectionCupRowsProgram
abbrev RationalPairedProjectionCupRowsProgram.QL := listBitEncoding Q
abbrev RationalPairedProjectionCupRowsProgram.QLL := listBitEncoding QL
abbrev RationalPairedProjectionCupRowsProgram.N := natBitEncoding
abbrev RationalPairedProjectionCupRowsProgram.NL := listBitEncoding N
abbrev RationalPairedProjectionCupRowsProgram.U := listBitEncoding unitBitEncoding
abbrev RationalPairedProjectionCupRowsProgram.EdgePair := prodBitEncoding N N
abbrev RationalPairedProjectionCupRowsProgram.EdgePairs := listBitEncoding EdgePair
abbrev RationalPairedProjectionCupRowsProgram.Source := prodBitEncoding QLL NL
abbrev WithInverse := prodBitEncoding Source QLL
abbrev RationalPairedProjectionCupRowsProgram.WithMarkers := prodBitEncoding WithInverse U
abbrev RationalPairedProjectionCupRowsProgram.Input := prodBitEncoding WithMarkers EdgePairs
private abbrev Selected := prodBitEncoding QLL NL
abbrev RationalPairedProjectionCupRowsProgram.Cleared :=
  listBitEncoding
    (prodBitEncoding (listBitEncoding intBitEncoding)
      intBitEncoding)

/-- Gather selected coefficient rows and print the complete cleared
cup system from those rows and a supplied inverse of their selected
minor. -/
noncomputable def rationalPairedProjectionCupClearedRowsProgram
    (stepConstant stepExponent : ℕ) :
    Program ((((List (List ℚ) × List ℕ) × List (List ℚ)) ×
      List Unit) × List (ℕ × ℕ))
      (List (List ℤ × ℤ)) Input Cleared := by
  let retained := projectFirst WithMarkers EdgePairs
  let triangles := projectSecond WithMarkers EdgePairs
  let withInverse := (projectFirst WithInverse U).comp retained
  let markers := (projectSecond WithInverse U).comp retained
  let source := (projectFirst Source QLL).comp withInverse
  let inverse := (projectSecond Source QLL).comp withInverse
  let selected :=
    (rationalPairedPivotSelectedCoefficientRowsProgram
      stepConstant stepExponent).comp source
  let rows := (projectFirst QLL NL).comp selected
  let columns := (projectSecond QLL NL).comp selected
  exact rationalKernelProjectionCupClearedRowsProgram.comp
    ((((rows.fanout inverse).fanout columns).fanout markers).fanout
      triangles)

/-- The program prints the cleared cup rows of the kernel projection built from the rows and
    columns selected by the paired pivot transcript. -/
@[simp] theorem rationalPairedProjectionCupClearedRowsProgram_run
    (stepConstant stepExponent : ℕ)
    (source : List (List ℚ) × List ℕ)
    (inverse : List (List ℚ))
    (markers : List Unit)
    (triangles : List (ℕ × ℕ)) :
    let selected :=
      (rationalPairedPivotSelectedCoefficientRowsProgram
        stepConstant stepExponent).run source
    (rationalPairedProjectionCupClearedRowsProgram
        stepConstant stepExponent).run
          (((source, inverse), markers), triangles) =
      rationalKernelProjectionCupClearedRowsProgram.run
        ((((selected.1, inverse), selected.2), markers),
          triangles) := by
  simp [rationalPairedProjectionCupClearedRowsProgram]

end SymPlGH.Complexity.Structured
