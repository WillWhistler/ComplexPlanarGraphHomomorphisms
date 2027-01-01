module

public import SymPlGH.Core.Finite.FiniteBooleanFourthDifferenceDotSign
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCosetFullGauge

/-!
# Edge and vertex gauges for the fourth-difference network

The evaluates graph edges in their ordered
endpoint positions. Each edge is its scalar times `ρ(x+y)`; expanding
the sum gives endpoint gauges and the bicharacter interaction. At a
vertex, the number of incident endpoint positions is its degree, so
the field is multiplied by `ρ^degree`. A loop contributes two such
positions. This file records the typed local quadratic laws before
any numeric table or graph-incidence printer is chosen.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable (dimension : ℕ)
variable (q : (Fin dimension → ZMod 2) → ℂˣ)
variable (hfour : ∀ a b c e x,
  groupFourthDerivative q a b c e x = 1)

private abbrev Colour :=
  TwistedBoolean (canonicalBooleanKappa dimension q hfour)

end SymPlGH.Core
