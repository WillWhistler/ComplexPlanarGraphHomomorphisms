module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWord

/-!
# Diagonal letters carried by the bare distinct-scope factor row

Each physically printed factor has a semantic diagonal-letter
certificate. The factor's scalar is the fixed reciprocal-crossing
scalar raised to the length of its public adjacent route. Nothing in
this certificate is additional input to the factor writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- The route scalar for one distinct-scope constraint is fixed by its
public scope and the one reciprocal crossing in the compiler. -/
noncomputable def publicDistinctScopeRouteScalar
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (input : PublicDistinctScopeInput L) : F :=
  ((R.inverseCrossingScalar ^
    (adjacentWordOfTable input.val.val.2
      (publicScopeRoutePerm input.val.val.1
        (input.val.val.2 + 1) input.val.property)).length : Fˣ) : F)

end SymPlGH.Bridge
