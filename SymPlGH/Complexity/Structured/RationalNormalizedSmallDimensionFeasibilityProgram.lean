module

public import SymPlGH.Complexity.Structured.RationalNormalizedLPWitnessProgram
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Exact normalized feasibility in dimensions zero and one

Unit mass is impossible with no variables. With one variable the only
possible normalized vector is `[1]`, so the physical witness
checker gives a complete decision program.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedSmallDimensionFeasibilityProgram.QL := listBitEncoding ratBitEncoding
open RationalNormalizedSmallDimensionFeasibilityProgram
abbrev RationalNormalizedSmallDimensionFeasibilityProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedSmallDimensionFeasibilityProgram.System := prodBitEncoding QLL QL

/-- A zero-column normalized system is always infeasible. -/
noncomputable def rationalNormalizedZeroColumnFeasibilityProgram :
    Program (List (List ℚ) × List ℚ) Bool
      System boolBitEncoding :=
  constant System boolBitEncoding false

/-- With no columns, normalized feasibility is false. -/
@[simp] theorem rationalNormalizedZeroColumnFeasibilityProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ) :
    rationalNormalizedZeroColumnFeasibilityProgram.run
      (rows, rhs) = false :=
  rfl

/-- Test the unique possible normalized vector in one dimension. -/
noncomputable def rationalNormalizedOneColumnFeasibilityProgram :
    Program (List (List ℚ) × List ℚ) Bool
      System boolBitEncoding :=
  rationalNormalizedLPWitnessProgram.comp
    ((Program.identity System).fanout
      (constant System QL [1]))

/-- In one column, normalized feasibility is the witness check of the vector `[1]`. -/
@[simp] theorem rationalNormalizedOneColumnFeasibilityProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ) :
    rationalNormalizedOneColumnFeasibilityProgram.run
      (rows, rhs) =
      rationalNormalizedLPWitnessProgram.run
        ((rows, rhs), [1]) :=
  rfl

end SymPlGH.Complexity.Structured
