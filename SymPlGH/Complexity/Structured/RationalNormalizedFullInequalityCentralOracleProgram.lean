module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityNormalizedOracleProgram
public import SymPlGH.Complexity.Structured.RationalCenteredCutProgram
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid central-cut oracle

The normalized optional row is re-bounded at the rational query
center. An absent row remains absent. The standard-TM2 composition
keeps the source and candidate frames explicit.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

abbrev RationalNormalizedFullInequalityCentralOracleProgram.Q := ratBitEncoding
open RationalNormalizedFullInequalityCentralOracleProgram
abbrev RationalNormalizedFullInequalityCentralOracleProgram.QL := listBitEncoding Q
abbrev RationalNormalizedFullInequalityCentralOracleProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedFullInequalityCentralOracleProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedFullInequalityCentralOracleProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedFullInequalityCentralOracleProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedFullInequalityCentralOracleProgram.Source := prodBitEncoding Basic Extra
abbrev RationalNormalizedFullInequalityCentralOracleProgram.Row := prodBitEncoding QL Q
abbrev RationalNormalizedFullInequalityCentralOracleProgram.OptionalRow := optionBitEncoding Row
abbrev RationalNormalizedFullInequalityCentralOracleProgram.Input := prodBitEncoding Source QL

/-- Re-bound a present rational row at the supplied rational center. -/
noncomputable def rationalOptionalCenteredCutProgram :
    Program (Option (List ℚ × ℚ) × List ℚ)
      (Option (List ℚ × ℚ))
      (prodBitEncoding OptionalRow QL) OptionalRow := by
  let I := prodBitEncoding OptionalRow QL
  let optional := projectFirst OptionalRow QL
  let vector := projectSecond OptionalRow QL
  let present := (optionSome Row).comp
    (rationalCenteredCutProgram.comp
      (((optionGetD Row ([], 0)).comp optional).fanout vector))
  let absent := constant I OptionalRow none
  let isPresent := (optionIsSome Row).comp optional
  exact (selectByBool OptionalRow).comp
    (isPresent.fanout (present.fanout absent))

/-- The program re-bounds a present row at the center and keeps `none`. -/
@[simp] theorem rationalOptionalCenteredCutProgram_run
    (row : Option (List ℚ × ℚ))
    (vector : List ℚ) :
    rationalOptionalCenteredCutProgram.run (row, vector) =
      row.map fun value =>
        rationalCenteredCutProgram.run (value, vector) := by
  cases row <;> simp [rationalOptionalCenteredCutProgram]

/-- Return the central cut derived from the first violated half-gap
inequality, or `none` when the rational candidate passes every row. -/
noncomputable def rationalNormalizedFullInequalityCentralOracleProgram :
    Program (((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) × List ℚ)
      (Option (List ℚ × ℚ))
      Input OptionalRow := by
  let vector := projectSecond Source QL
  exact rationalOptionalCenteredCutProgram.comp
    (rationalNormalizedFullInequalityNormalizedOracleProgram.fanout
      vector)

/-- The oracle returns the normalized violated row, re-bounded at the candidate, or `none`. -/
@[simp] theorem rationalNormalizedFullInequalityCentralOracleProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (vector : List ℚ) :
    rationalNormalizedFullInequalityCentralOracleProgram.run
        (source, vector) =
      (rationalNormalizedFullInequalityNormalizedOracleProgram.run
        (source, vector)).map fun row =>
          rationalCenteredCutProgram.run (row, vector) := by
  simp only [rationalNormalizedFullInequalityCentralOracleProgram,
    Program.comp_run, Program.fanout_run,
    rationalOptionalCenteredCutProgram_run,
    projectSecond_run]

end SymPlGH.Complexity.Structured
