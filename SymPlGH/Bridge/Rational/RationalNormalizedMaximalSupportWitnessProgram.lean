module

public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalShiftedWitnessTableProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedShiftedWitnessAverageProgram
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid maximal-support witness printer

The physical normalized witness program supplies a base point and
gates infeasible sources. For each physical coordinate, the shifted
witness table supplies an optional normalized point. The costed
average converts present shifted points back to original coordinates,
uses the base for absent slots, and averages all slots with the base.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev QL_rationalNormalizedMaximalSupportWitnessProgram := listBitEncoding ratBitEncoding
abbrev QLL_rationalNormalizedMaximalSupportWitnessProgram := listBitEncoding QL_rationalNormalizedMaximalSupportWitnessProgram
abbrev UL_rationalNormalizedMaximalSupportWitnessProgram := listBitEncoding unitBitEncoding
abbrev System_rationalNormalizedMaximalSupportWitnessProgram := prodBitEncoding QLL_rationalNormalizedMaximalSupportWitnessProgram QL_rationalNormalizedMaximalSupportWitnessProgram
abbrev Raw_rationalNormalizedMaximalSupportWitnessProgram := prodBitEncoding System_rationalNormalizedMaximalSupportWitnessProgram UL_rationalNormalizedMaximalSupportWitnessProgram
abbrev Output_rationalNormalizedMaximalSupportWitnessProgram := optionBitEncoding QL_rationalNormalizedMaximalSupportWitnessProgram

/-- A single standard-TM2 program for an optional normalized rational
point whose support is maximal when the witness components are sound. -/
noncomputable def rationalNormalizedMaximalSupportWitnessProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      (Option (List ℚ)) Raw_rationalNormalizedMaximalSupportWitnessProgram Output_rationalNormalizedMaximalSupportWitnessProgram := by
  let baseOption := rationalNormalizedPhysicalWitnessProgram
  let base := (optionGetD QL_rationalNormalizedMaximalSupportWitnessProgram []).comp baseOption
  let table := rationalNormalizedPhysicalShiftedWitnessTableProgram
  let average := rationalNormalizedShiftedWitnessAverageProgram.comp
    (((Program.identity Raw_rationalNormalizedMaximalSupportWitnessProgram).fanout base).fanout table)
  let accepted := (optionSome QL_rationalNormalizedMaximalSupportWitnessProgram).comp average
  let rejected := constant Raw_rationalNormalizedMaximalSupportWitnessProgram Output_rationalNormalizedMaximalSupportWitnessProgram none
  let present := (optionIsSome QL_rationalNormalizedMaximalSupportWitnessProgram).comp baseOption
  exact (selectByBool Output_rationalNormalizedMaximalSupportWitnessProgram).comp
    (present.fanout (accepted.fanout rejected))

end SymPlGH.Bridge
