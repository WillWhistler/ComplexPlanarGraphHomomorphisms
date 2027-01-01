module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctFactorBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound

/-!
# Uniform structural budget for a bare distinct-scope CSP instance

The public factor-row printer uses one fixed physical resource bundle.
Every printed actual factor has the same source-width budget.  The
typed semantic letter row therefore fits the physical-word
prefix cap without adding certificates to the public source.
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

variable {F : Type} [Field F] {d : ℕ}

end SymPlGH.Bridge
