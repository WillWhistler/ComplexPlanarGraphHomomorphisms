module

public import SymPlGH.Bridge.Rational.RationalNormalizedAllDimensionDecisionFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedUnitGaussianWitness
public import SymPlGH.Bridge.Rational.RationalNormalizedSurvivorInflation
public import SymPlGH.Complexity.Structured.RationalNormalizedGreedyDeletionFoldProgram
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Total physical normalized rational witness program

The raw source consists of rational equality rows, right-hand sides,
and a physical column frame. An exact feasibility gate returns
`none` for infeasible systems. The other branch applies the costed
greedy deletion fold, solves its reduced source after adjoining the
unit-mass equation, and scatters the reduced solution through the
surviving original indices into the initial column frame.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev QL_rationalNormalizedPhysicalWitnessProgram := listBitEncoding ratBitEncoding
abbrev QLL_rationalNormalizedPhysicalWitnessProgram := listBitEncoding QL_rationalNormalizedPhysicalWitnessProgram
abbrev UL_rationalNormalizedPhysicalWitnessProgram := listBitEncoding unitBitEncoding
abbrev NL_rationalNormalizedPhysicalWitnessProgram := listBitEncoding natBitEncoding
abbrev Basic_rationalNormalizedPhysicalWitnessProgram := prodBitEncoding QLL_rationalNormalizedPhysicalWitnessProgram QL_rationalNormalizedPhysicalWitnessProgram
abbrev Raw_rationalNormalizedPhysicalWitnessProgram := prodBitEncoding Basic_rationalNormalizedPhysicalWitnessProgram UL_rationalNormalizedPhysicalWitnessProgram
private abbrev State := prodBitEncoding Raw_rationalNormalizedPhysicalWitnessProgram NL_rationalNormalizedPhysicalWitnessProgram
abbrev Output_rationalNormalizedPhysicalWitnessProgram := optionBitEncoding QL_rationalNormalizedPhysicalWitnessProgram

/-- Decide feasibility and, when feasible, print the reduced
Gaussian witness in the original column frame. -/
noncomputable def rationalNormalizedPhysicalWitnessProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      (Option (List ℚ)) Raw_rationalNormalizedPhysicalWitnessProgram Output_rationalNormalizedPhysicalWitnessProgram := by
  let final := rationalNormalizedGreedyDeletionSourceProgram
  let reduced := (projectFirst Raw_rationalNormalizedPhysicalWitnessProgram NL_rationalNormalizedPhysicalWitnessProgram).comp final
  let survivors := (projectSecond Raw_rationalNormalizedPhysicalWitnessProgram NL_rationalNormalizedPhysicalWitnessProgram).comp final
  let reducedWitness :=
    rationalNormalizedUnitGaussianWitnessProgram.comp reduced
  let originalMarkers := projectSecond Basic_rationalNormalizedPhysicalWitnessProgram UL_rationalNormalizedPhysicalWitnessProgram
  let inflated := rationalNormalizedSurvivorInflationProgram.comp
    ((survivors.fanout reducedWitness).fanout originalMarkers)
  let accepted := (optionSome QL_rationalNormalizedPhysicalWitnessProgram).comp inflated
  let rejected := constant Raw_rationalNormalizedPhysicalWitnessProgram Output_rationalNormalizedPhysicalWitnessProgram none
  let feasible := rationalNormalizedAllDimensionDecisionProgram
  exact (selectByBool Output_rationalNormalizedPhysicalWitnessProgram).comp
    (feasible.fanout (accepted.fanout rejected))

end SymPlGH.Bridge
