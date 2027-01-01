module

public import SymPlGH.Complexity.Structured.RationalNormalizedDimensionDispatchProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedSmallDimensionFeasibilityProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedLPWitnessProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import Mathlib.Tactic

/-!
# Exact finite readout of the dimension dispatcher

The zero- and one-column branches need no hypothesis on the supplied
large-dimension program. The only premise in the uniform theorem is
correctness of that supplied program for at least two columns.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

private abbrev QL := listBitEncoding ratBitEncoding
private abbrev QLL := listBitEncoding QL
private abbrev UL := listBitEncoding unitBitEncoding
private abbrev Basic := prodBitEncoding QLL QL
private abbrev Raw := prodBitEncoding Basic UL

end SymPlGH.Bridge
