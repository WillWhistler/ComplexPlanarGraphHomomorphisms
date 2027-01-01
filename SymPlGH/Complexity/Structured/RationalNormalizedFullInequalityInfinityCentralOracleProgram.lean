module

public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityOracleProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityInfinityProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityCentralOracleProgram
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Full half-gap oracle with unit-infinity central cuts

The outer option distinguishes accepted rational centers from violated
rows. The inner option distinguishes an inconsistent zero row from a
nonzero row. A nonzero row is divided by its largest absolute
coefficient and re-bounded at the exact rational center.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

set_option maxRecDepth 8192

abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.Q := ratBitEncoding
open RationalNormalizedFullInequalityInfinityCentralOracleProgram
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.QL := listBitEncoding Q
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.Extra := prodBitEncoding QLL UL
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.Source := prodBitEncoding Basic Extra
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.Input := prodBitEncoding Source QL
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.Row := prodBitEncoding QL Q
abbrev RationalNormalizedFullInequalityInfinityCentralOracleProgram.OptionalRow := optionBitEncoding Row
abbrev DoubleOptionalRow := optionBitEncoding OptionalRow

/-- Centralize only the nonzero normal while retaining both option
constructor tags. -/
noncomputable def rationalDoubleOptionalCenteredCutProgram :
    Program (Option (Option (List ℚ × ℚ)) × List ℚ)
      (Option (Option (List ℚ × ℚ)))
      (prodBitEncoding DoubleOptionalRow QL)
      DoubleOptionalRow := by
  let I := prodBitEncoding DoubleOptionalRow QL
  let outer := projectFirst DoubleOptionalRow QL
  let vector := projectSecond DoubleOptionalRow QL
  let inner := (optionGetD OptionalRow none).comp outer
  let centered := rationalOptionalCenteredCutProgram.comp
    (inner.fanout vector)
  let present := (optionSome OptionalRow).comp centered
  let absent := constant I DoubleOptionalRow none
  let isPresent := (optionIsSome OptionalRow).comp outer
  exact (selectByBool DoubleOptionalRow).comp
    (isPresent.fanout (present.fanout absent))

/-- The program re-bounds a present nonzero row at the center and keeps both absence cases. -/
@[simp] theorem rationalDoubleOptionalCenteredCutProgram_run
    (result : Option (Option (List ℚ × ℚ)))
    (vector : List ℚ) :
    rationalDoubleOptionalCenteredCutProgram.run
        (result, vector) =
      result.map fun inner =>
        inner.map fun row =>
          rationalCenteredCutProgram.run (row, vector) := by
  cases result with
  | none => simp [rationalDoubleOptionalCenteredCutProgram]
  | some inner =>
      cases inner <;>
        simp [rationalDoubleOptionalCenteredCutProgram]

/-- On a physical rational source and candidate, report acceptance,
an inconsistent zero row, or a unit-infinity central cut. -/
noncomputable def rationalNormalizedFullInequalityInfinityCentralOracleProgram :
    Program (((List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit)) × List ℚ)
      (Option (Option (List ℚ × ℚ)))
      Input DoubleOptionalRow := by
  let vector := projectSecond Source QL
  let normalized :=
    (mapOptionProgram
      rationalPrintedInequalityInfinityProgram ([], 0)).comp
        rationalNormalizedFullInequalityOracleProgram
  exact rationalDoubleOptionalCenteredCutProgram.comp
    (normalized.fanout vector)

/-- The oracle returns, for a violated row, its unit-infinity normalization as a central cut
    through the candidate, or `none` when the candidate is accepted. -/
@[simp] theorem rationalNormalizedFullInequalityInfinityCentralOracleProgram_run
    (source : (List (List ℚ) × List ℚ) ×
      (List (List ℚ) × List Unit))
    (vector : List ℚ) :
    rationalNormalizedFullInequalityInfinityCentralOracleProgram.run
        (source, vector) =
      (rationalNormalizedFullInequalityOracleProgram.run
        (source, vector)).map fun row =>
          (rationalPrintedInequalityInfinityProgram.run row).map
            fun normalized =>
              rationalCenteredCutProgram.run
                (normalized, vector) := by
  simp only [
    rationalNormalizedFullInequalityInfinityCentralOracleProgram,
    Program.comp_run, Program.fanout_run,
    mapOptionProgram_run,
    rationalDoubleOptionalCenteredCutProgram_run,
    projectSecond_run, Option.map_map]
  rfl

end SymPlGH.Complexity.Structured
