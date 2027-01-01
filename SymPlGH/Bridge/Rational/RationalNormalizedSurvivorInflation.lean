module

public import SymPlGH.Bridge.Rational.RationalSelectedColumnScatterFinite
public import Mathlib.Tactic

/-!
# Source-paid inflation of a reduced normalized witness

The surviving original column indices and reduced rational values
are both physically framed. Original unit markers supply the output
dimension. The selected-column scatter machine places each value at
its original coordinate and prints zero at deleted coordinates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

abbrev QL_rationalNormalizedSurvivorInflation := listBitEncoding ratBitEncoding
abbrev NL_rationalNormalizedSurvivorInflation := listBitEncoding natBitEncoding
abbrev RationalNormalizedSurvivorInflation.UL := listBitEncoding unitBitEncoding
open RationalNormalizedSurvivorInflation
abbrev Source_rationalNormalizedSurvivorInflation :=
  prodBitEncoding (prodBitEncoding NL_rationalNormalizedSurvivorInflation QL_rationalNormalizedSurvivorInflation) UL

/-- Restore a reduced rational witness to the physical original
column frame. Repeated indices add their contributions. -/
noncomputable def rationalNormalizedSurvivorInflationProgram :
    Program ((List ℕ × List ℚ) × List Unit)
      (List ℚ) Source_rationalNormalizedSurvivorInflation QL_rationalNormalizedSurvivorInflation :=
  rationalSelectedColumnScatterProgram

end SymPlGH.Bridge
