module

public import SymPlGH.Bridge.Rational.RationalGaussianIndependentColumnWitnessFinite
public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedSourceProgram
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow

/-!
# Source-paid Gaussian witness with the unit-mass equation

The physical normalized source contains the original rational
equality rows, right-hand side, and column markers. This adapter
prints the actual all-one equation with right-hand side one before
the independent-column Gaussian witness program runs. Thus column
independence is needed for the unit-augmented matrix, as supplied by
minimal-support reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

abbrev QL_rationalNormalizedUnitGaussianWitness := listBitEncoding ratBitEncoding
abbrev QLL_rationalNormalizedUnitGaussianWitness := listBitEncoding QL_rationalNormalizedUnitGaussianWitness
abbrev UL_rationalNormalizedUnitGaussianWitness := listBitEncoding unitBitEncoding
abbrev Basic_rationalNormalizedUnitGaussianWitness := prodBitEncoding QLL_rationalNormalizedUnitGaussianWitness QL_rationalNormalizedUnitGaussianWitness
abbrev RationalNormalizedUnitGaussianWitness.Raw := prodBitEncoding Basic_rationalNormalizedUnitGaussianWitness UL_rationalNormalizedUnitGaussianWitness
open RationalNormalizedUnitGaussianWitness

/-- Append the unit-mass equation and print the unique normalized
rational witness when the resulting columns are independent. -/
noncomputable def rationalNormalizedUnitGaussianWitnessProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      (List ℚ) Raw QL_rationalNormalizedUnitGaussianWitness := by
  let system := projectFirst Basic_rationalNormalizedUnitGaussianWitness UL_rationalNormalizedUnitGaussianWitness
  let markers := projectSecond Basic_rationalNormalizedUnitGaussianWitness UL_rationalNormalizedUnitGaussianWitness
  let extra := (constant Raw QLL_rationalNormalizedUnitGaussianWitness []).fanout markers
  let joined := rationalNormalizedJoinedSourceProgram.comp
    (system.fanout extra)
  exact rationalGaussianIndependentColumnWitnessProgram.comp
    (joined.fanout markers)

/-- The unit witness program computes a normalised witness by Gaussian elimination. -/
@[simp] theorem rationalNormalizedUnitGaussianWitnessProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) :
    rationalNormalizedUnitGaussianWitnessProgram.run
        ((rows, rhs), markers) =
      rationalGaussianIndependentColumnWitnessProgram.run
        ((rows ++ [List.replicate markers.length (1 : ℚ)],
          rhs ++ [1]), markers) := by
  simp [rationalNormalizedUnitGaussianWitnessProgram]

end SymPlGH.Bridge
