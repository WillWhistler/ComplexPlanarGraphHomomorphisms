module

/-!
# Shared notations of `SymPlGH/Even/Direct/Elim`

Notations that several files of `SymPlGH/Even/Direct/Elim` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Record.Direct.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Record.Direct.Notation.NW

set_option hygiene false in
/-- `NW` abbreviates a term built from `nodeW`. -/
scoped notation "NW" => nodeW X NT Tb Dd.progOf Dd.addrOf Dd.raOf (decoCapOf NT Dd)
  (nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf rdF)
  (nodeTurnsOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (routeTabVOf hpos X Dd.progOf Dd.addrOf Dd.segsAt transportLabel coreOf (stripLetterVal Dd.segsAt)) rail)
  (nodeCarriedOf X NT Tb Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt
    (cwDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf)
    (cvDecoOf NT Dd.progOf Dd.addrOf Dd.raOf Dd.cutsAt Dd.segsAt Dd.memOf) (Dd.resetFlags NT))

end SymPlGH.Record.Direct.Notation.NW
