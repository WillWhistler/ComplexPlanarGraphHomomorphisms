module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityOracleProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityNormalizeProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Source-paid normalized half-gap cut oracle

A violated integer-coefficient row is divided by one plus its
absolute-coefficient sum. The absent result remains absent.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.Q := ratBitEncoding
open RationalNormalizedFullInequalityNormalizedOracleProgram
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.QL := listBitEncoding Q
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.QLL := listBitEncoding QL
private abbrev I := intBitEncoding
private abbrev IL := listBitEncoding I
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.Source := prodBitEncoding Basic Extra
abbrev RationalNormalizedFullInequalityNormalizedOracleProgram.Input := prodBitEncoding Source QL
abbrev NormalizedRow := prodBitEncoding QL Q

/-- Return the first violated half-gap row, scaled to rational
absolute-coefficient sum strictly below one. -/
noncomputable def rationalNormalizedFullInequalityNormalizedOracleProgram :
    Program (((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) × List ℚ)
      (Option (List ℚ × ℚ))
      Input (optionBitEncoding NormalizedRow) :=
  (mapOptionProgram
    rationalPrintedInequalityNormalizeProgram ([], 0)).comp
      rationalNormalizedFullInequalityOracleProgram

/-- The oracle normalizes the violated row returned by the full inequality oracle. -/
@[simp] theorem rationalNormalizedFullInequalityNormalizedOracleProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (vector : List ℚ) :
    rationalNormalizedFullInequalityNormalizedOracleProgram.run
        (source, vector) =
      (rationalNormalizedFullInequalityOracleProgram.run
        (source, vector)).map
          rationalPrintedInequalityNormalizeProgram.run := by
  simp only [
    rationalNormalizedFullInequalityNormalizedOracleProgram,
    Program.comp_run, mapOptionProgram_run]

end SymPlGH.Complexity.Structured
