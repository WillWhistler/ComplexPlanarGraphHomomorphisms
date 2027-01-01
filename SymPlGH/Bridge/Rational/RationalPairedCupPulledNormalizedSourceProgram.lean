module

public import SymPlGH.Bridge.Rational.RationalPairedProjectionCupPulledRowsProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedSourceProgram

/-!
# Normalized cup source on arbitrary LP variables

The input supplies the physical columns of the linear map from LP
variables to signed triangle chains. The program computes projection
cup rows on those variables, joins the ordinary equalities, and
appends the unit-mass row and source-relative support gap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev Q_rationalPairedCupPulledNormalizedSourceProgram := ratBitEncoding
abbrev QL_rationalPairedCupPulledNormalizedSourceProgram := listBitEncoding Q_rationalPairedCupPulledNormalizedSourceProgram
abbrev QLL_rationalPairedCupPulledNormalizedSourceProgram := listBitEncoding QL_rationalPairedCupPulledNormalizedSourceProgram
abbrev N_rationalPairedCupPulledNormalizedSourceProgram := natBitEncoding
abbrev NL_rationalPairedCupPulledNormalizedSourceProgram := listBitEncoding N_rationalPairedCupPulledNormalizedSourceProgram
abbrev U_rationalPairedCupPulledNormalizedSourceProgram := listBitEncoding unitBitEncoding
abbrev Basic_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupPulledNormalizedSourceProgram QL_rationalPairedCupPulledNormalizedSourceProgram
abbrev Source_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupPulledNormalizedSourceProgram NL_rationalPairedCupPulledNormalizedSourceProgram
abbrev WithMarkers_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding Source_rationalPairedCupPulledNormalizedSourceProgram U_rationalPairedCupPulledNormalizedSourceProgram
abbrev EdgePair_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding N_rationalPairedCupPulledNormalizedSourceProgram N_rationalPairedCupPulledNormalizedSourceProgram
abbrev EdgePairs_rationalPairedCupPulledNormalizedSourceProgram := listBitEncoding EdgePair_rationalPairedCupPulledNormalizedSourceProgram
abbrev RationalPairedCupPulledNormalizedSourceProgram.CupInput := prodBitEncoding WithMarkers_rationalPairedCupPulledNormalizedSourceProgram EdgePairs_rationalPairedCupPulledNormalizedSourceProgram
open RationalPairedCupPulledNormalizedSourceProgram
abbrev PulledInput := prodBitEncoding CupInput QLL_rationalPairedCupPulledNormalizedSourceProgram
abbrev Extra_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding PulledInput U_rationalPairedCupPulledNormalizedSourceProgram
abbrev Input_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding Basic_rationalPairedCupPulledNormalizedSourceProgram Extra_rationalPairedCupPulledNormalizedSourceProgram
abbrev Output_rationalPairedCupPulledNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupPulledNormalizedSourceProgram QL_rationalPairedCupPulledNormalizedSourceProgram

/-- Print ordinary equalities, pulled-back projection cup equations,
and the all-one normalization equation as one rational source. -/
noncomputable def rationalPairedCupPulledNormalizedSourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (List ℚ)) × List Unit))
      (List (List ℚ) × List ℚ) Input_rationalPairedCupPulledNormalizedSourceProgram Output_rationalPairedCupPulledNormalizedSourceProgram := by
  let basic := projectFirst Basic_rationalPairedCupPulledNormalizedSourceProgram Extra_rationalPairedCupPulledNormalizedSourceProgram
  let extra := projectSecond Basic_rationalPairedCupPulledNormalizedSourceProgram Extra_rationalPairedCupPulledNormalizedSourceProgram
  let pulledInput := (projectFirst PulledInput U_rationalPairedCupPulledNormalizedSourceProgram).comp extra
  let markers := (projectSecond PulledInput U_rationalPairedCupPulledNormalizedSourceProgram).comp extra
  let cupRows :=
    rationalPairedProjectionCupPulledRowsProgram.comp
      pulledInput
  exact rationalNormalizedJoinedSourceProgram.comp
    (basic.fanout (cupRows.fanout markers))

/-- The pulled normalized source program computes the source system. -/
@[simp] theorem rationalPairedCupPulledNormalizedSourceProgram_run
    (basic : List (List ℚ) × List ℚ)
    (cupInput : ((List (List ℚ) × List ℕ) × List Unit) ×
      List (ℕ × ℕ))
    (chainColumns : List (List ℚ))
    (markers : List Unit) :
    rationalPairedCupPulledNormalizedSourceProgram.run
        (basic, ((cupInput, chainColumns), markers)) =
      rationalNormalizedJoinedSourceProgram.run
        (basic,
          (rationalPairedProjectionCupPulledRowsProgram.run
            (cupInput, chainColumns), markers)) := by
  simp [rationalPairedCupPulledNormalizedSourceProgram]

/-- Print the complete normalized augmented source word. -/
noncomputable def rationalPairedCupPulledNormalizedAugmentedProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (List ℚ)) × List Unit))
      (List (List ℚ)) Input_rationalPairedCupPulledNormalizedSourceProgram QLL_rationalPairedCupPulledNormalizedSourceProgram :=
  rationalAugmentedRowsProgram.comp
    rationalPairedCupPulledNormalizedSourceProgram

/-- The pulled normalized augmented program computes the augmented system. -/
@[simp] theorem rationalPairedCupPulledNormalizedAugmentedProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (List ℚ)) × List Unit)) :
    rationalPairedCupPulledNormalizedAugmentedProgram.run input =
      rationalAugmentedRowsProgram.run
        (rationalPairedCupPulledNormalizedSourceProgram.run input) := rfl

/-- Compute the positive-coordinate threshold from the complete
pulled-back normalized source. -/
noncomputable def rationalPairedCupPulledNormalizedGapProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (List ℚ)) × List Unit))
      ℚ Input_rationalPairedCupPulledNormalizedSourceProgram Q_rationalPairedCupPulledNormalizedSourceProgram :=
  rationalSourceGapProgram.comp
    rationalPairedCupPulledNormalizedAugmentedProgram

/-- The pulled normalized gap program computes the gap. -/
@[simp] theorem rationalPairedCupPulledNormalizedGapProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (List ℚ)) × List Unit)) :
    rationalPairedCupPulledNormalizedGapProgram.run input =
      rationalSourceGapProgram.run
        (rationalPairedCupPulledNormalizedAugmentedProgram.run input) :=
  rfl

end SymPlGH.Bridge
