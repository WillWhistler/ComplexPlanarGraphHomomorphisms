module

public import SymPlGH.Statement.Defs
public import Mathlib.Tactic

/-!
# Charge balance for bipartite Holant instances

An edge has one port on each side. Give its left occurrence charge
`q` and its right occurrence charge `-q`. Their total is zero for
every edge assignment. This finite counting identity works for all
well-formed inputs; planarity plays no role.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

/-- The charge of one row under an edge assignment. -/
def rowCharge {d e : ℕ} (q : Fin d → ℤ)
    (assignment : Fin e → Fin d) (row : Row e) : ℤ :=
  (row.ports.map (fun edge => q (assignment edge))).sum

end SymPlGH.Problem
