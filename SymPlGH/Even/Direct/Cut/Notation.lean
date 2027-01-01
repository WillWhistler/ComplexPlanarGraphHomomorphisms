module

/-!
# Shared notations of `SymPlGH/Even/Direct/Cut`

Notations that several files of `SymPlGH/Even/Direct/Cut` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.RD

set_option hygiene false in
/-- `RD` abbreviates a term built from `CutGraph.termDeco`. -/
scoped notation "RD" => CutGraph.termDeco (routeTableSide X).NT (routeTableSide X).NT.listOne
  (letterSrcAt (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (routeRail X)
  (respellState p)

end SymPlGH.Record.Direct.Notation.RD
