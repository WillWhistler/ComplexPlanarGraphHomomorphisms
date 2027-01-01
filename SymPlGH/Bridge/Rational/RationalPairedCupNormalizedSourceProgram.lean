module

public import SymPlGH.Bridge.Rational.RationalPairedProjectionCupComputedRowsProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedSourceProgram

/-!
# Normalized LP source from computed projection cup rows

The selected-minor projection supplies all rational cup equations.
This program joins them with supplied ordinary equality rows and
adds the mass-one equation. Edge markers pay for projection columns;
separate variable markers pay for the final mass-one row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev Q_rationalPairedCupNormalizedSourceProgram := ratBitEncoding
abbrev QL_rationalPairedCupNormalizedSourceProgram := listBitEncoding Q_rationalPairedCupNormalizedSourceProgram
abbrev QLL_rationalPairedCupNormalizedSourceProgram := listBitEncoding QL_rationalPairedCupNormalizedSourceProgram
abbrev N_rationalPairedCupNormalizedSourceProgram := natBitEncoding
abbrev NL_rationalPairedCupNormalizedSourceProgram := listBitEncoding N_rationalPairedCupNormalizedSourceProgram
abbrev U_rationalPairedCupNormalizedSourceProgram := listBitEncoding unitBitEncoding
abbrev Basic_rationalPairedCupNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupNormalizedSourceProgram QL_rationalPairedCupNormalizedSourceProgram
abbrev Source_rationalPairedCupNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupNormalizedSourceProgram NL_rationalPairedCupNormalizedSourceProgram
abbrev WithEdgeMarkers := prodBitEncoding Source_rationalPairedCupNormalizedSourceProgram U_rationalPairedCupNormalizedSourceProgram
abbrev EdgePair_rationalPairedCupNormalizedSourceProgram := prodBitEncoding N_rationalPairedCupNormalizedSourceProgram N_rationalPairedCupNormalizedSourceProgram
abbrev EdgePairs_rationalPairedCupNormalizedSourceProgram := listBitEncoding EdgePair_rationalPairedCupNormalizedSourceProgram
abbrev RationalPairedCupNormalizedSourceProgram.CupInput :=
  prodBitEncoding WithEdgeMarkers EdgePairs_rationalPairedCupNormalizedSourceProgram
open RationalPairedCupNormalizedSourceProgram
abbrev Extra_rationalPairedCupNormalizedSourceProgram := prodBitEncoding CupInput U_rationalPairedCupNormalizedSourceProgram
abbrev Input_rationalPairedCupNormalizedSourceProgram := prodBitEncoding Basic_rationalPairedCupNormalizedSourceProgram Extra_rationalPairedCupNormalizedSourceProgram
abbrev Output_rationalPairedCupNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupNormalizedSourceProgram QL_rationalPairedCupNormalizedSourceProgram

/-- Print ordinary rows, computed projection cup rows, and the
unit-mass row as one rational equality system. -/
noncomputable def rationalPairedCupNormalizedSourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List Unit))
      (List (List ℚ) × List ℚ) Input_rationalPairedCupNormalizedSourceProgram Output_rationalPairedCupNormalizedSourceProgram := by
  let basic := projectFirst Basic_rationalPairedCupNormalizedSourceProgram Extra_rationalPairedCupNormalizedSourceProgram
  let extra := projectSecond Basic_rationalPairedCupNormalizedSourceProgram Extra_rationalPairedCupNormalizedSourceProgram
  let cupInput := (projectFirst CupInput U_rationalPairedCupNormalizedSourceProgram).comp extra
  let variableMarkers := (projectSecond CupInput U_rationalPairedCupNormalizedSourceProgram).comp extra
  let cupRows :=
    rationalPairedProjectionCupComputedRationalRowsProgram.comp
      cupInput
  exact rationalNormalizedJoinedSourceProgram.comp
    (basic.fanout (cupRows.fanout variableMarkers))

/-- The normalized source program computes the source system. -/
@[simp] theorem rationalPairedCupNormalizedSourceProgram_run
    (baseRows : List (List ℚ)) (baseRHS : List ℚ)
    (source : List (List ℚ) × List ℕ)
    (edgeMarkers variableMarkers : List Unit)
    (triangles : List (ℕ × ℕ)) :
    rationalPairedCupNormalizedSourceProgram.run
        ((baseRows, baseRHS),
          (((source, edgeMarkers), triangles),
            variableMarkers)) =
      rationalNormalizedJoinedSourceProgram.run
        ((baseRows, baseRHS),
          (rationalPairedProjectionCupComputedRationalRowsProgram.run
            ((source, edgeMarkers), triangles),
            variableMarkers)) := by
  simp [rationalPairedCupNormalizedSourceProgram]

/-- Print the complete normalized system as augmented rational
rows for source-bit bounds and the LP feasibility machine. -/
noncomputable def rationalPairedCupNormalizedAugmentedSourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List Unit))
      (List (List ℚ)) Input_rationalPairedCupNormalizedSourceProgram QLL_rationalPairedCupNormalizedSourceProgram :=
  rationalAugmentedRowsProgram.comp
    rationalPairedCupNormalizedSourceProgram

/-- The augmented source program computes the augmented rows of the paired cup system. -/
@[simp] theorem rationalPairedCupNormalizedAugmentedSourceProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List Unit)) :
    rationalPairedCupNormalizedAugmentedSourceProgram.run input =
      rationalAugmentedRowsProgram.run
        (rationalPairedCupNormalizedSourceProgram.run input) := rfl

/-- Compute the support threshold from the complete normalized
augmented source word. -/
noncomputable def rationalPairedCupNormalizedGapProgram :
    Program ((List (List ℚ) × List ℚ) ×
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List Unit))
      ℚ Input_rationalPairedCupNormalizedSourceProgram Q_rationalPairedCupNormalizedSourceProgram :=
  rationalSourceGapProgram.comp
    rationalPairedCupNormalizedAugmentedSourceProgram

/-- The gap program computes the source gap of the paired cup system. -/
@[simp] theorem rationalPairedCupNormalizedGapProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List Unit)) :
    rationalPairedCupNormalizedGapProgram.run input =
      rationalSourceGapProgram.run
        (rationalPairedCupNormalizedAugmentedSourceProgram.run
          input) := rfl

end SymPlGH.Bridge
