module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalitySourceProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityOracleProgram

/-!
# Source-paid half-gap candidate oracle

The complete normalized source constructor and exact rational
inequality scanner form one standard-TM2 program. The candidate vector
is a separate framed field of the input word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

abbrev RationalNormalizedFullInequalityOracleProgram.Q := ratBitEncoding
open RationalNormalizedFullInequalityOracleProgram
abbrev RationalNormalizedFullInequalityOracleProgram.QL := listBitEncoding Q
abbrev RationalNormalizedFullInequalityOracleProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedFullInequalityOracleProgram.I := intBitEncoding
abbrev RationalNormalizedFullInequalityOracleProgram.IL := listBitEncoding I
abbrev RationalNormalizedFullInequalityOracleProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedFullInequalityOracleProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedFullInequalityOracleProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedFullInequalityOracleProgram.Source := prodBitEncoding Basic Extra
abbrev RationalNormalizedFullInequalityOracleProgram.Input := prodBitEncoding Source QL
abbrev RationalNormalizedFullInequalityOracleProgram.Row := prodBitEncoding IL Q

/-- Print the half-gap inequalities from the framed normalized source
and return the first row violated by the supplied rational candidate. -/
noncomputable def rationalNormalizedFullInequalityOracleProgram :
    Program (((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) × List ℚ)
      (Option (List ℤ × ℚ))
      Input (optionBitEncoding Row) := by
  let source := projectFirst Source QL
  let vector := projectSecond Source QL
  let rows := rationalNormalizedFullInequalitySourceProgram.comp
    source
  exact rationalPrintedInequalityOracleProgram.comp
    (rows.fanout vector)

/-- The oracle prints the full relaxed inequality source and returns its first row violated by the
    candidate. -/
@[simp] theorem rationalNormalizedFullInequalityOracleProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (vector : List ℚ) :
    rationalNormalizedFullInequalityOracleProgram.run
        (source, vector) =
      rationalPrintedInequalityOracleProgram.run
        (rationalNormalizedFullInequalitySourceProgram.run
          source, vector) := rfl

end SymPlGH.Complexity.Structured
