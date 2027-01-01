module

/-!
# Shared notations of `SymPlGH/Decision/Bounded`

Notations that several files of `SymPlGH/Decision/Bounded` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Decision.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it declared
them.
-/

@[expose] public section

namespace SymPlGH.Decision.Notation.κ

set_option hygiene false in
/-- `κ` abbreviates `cnMap (dK := dK) (o := o) (Zk := Zk)`. -/
scoped notation "κ" => cnMap (dK := dK) (o := o) (Zk := Zk)

end SymPlGH.Decision.Notation.κ
