module

public import SymPlGH.Bridge.Rational.RationalNormalizedDimensionDispatchFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedEllipsoidDecisionFinite

/-!
# Exact normalized rational feasibility in every finite dimension

The complete physical input consists of rational equality rows, a
right-hand side, and one unit marker per variable. The standard-TM2
program uses the exact zero- and one-column clients and the costed
ellipsoid client from dimension two onward.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

abbrev QL_rationalNormalizedAllDimensionDecisionFinite := listBitEncoding ratBitEncoding
abbrev QLL_rationalNormalizedAllDimensionDecisionFinite := listBitEncoding QL_rationalNormalizedAllDimensionDecisionFinite
abbrev UL_rationalNormalizedAllDimensionDecisionFinite := listBitEncoding unitBitEncoding
abbrev Raw_rationalNormalizedAllDimensionDecisionFinite := prodBitEncoding (prodBitEncoding QLL_rationalNormalizedAllDimensionDecisionFinite QL_rationalNormalizedAllDimensionDecisionFinite) UL_rationalNormalizedAllDimensionDecisionFinite

/-- A standard-TM2 Boolean program for complete physical normalized
rational systems, including zero and one variables. -/
noncomputable def rationalNormalizedAllDimensionDecisionProgram :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Raw_rationalNormalizedAllDimensionDecisionFinite boolBitEncoding :=
  rationalNormalizedDimensionDispatchProgram
    rationalNormalizedEllipsoidDecisionProgram

end SymPlGH.Bridge
