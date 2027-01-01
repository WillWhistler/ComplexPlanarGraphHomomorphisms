module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Cap`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Cap` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.Wc_hWc

set_option hygiene false in
/-- `Wc` abbreviates `WireCell.lifts A.C`. -/
scoped notation "Wc" => WireCell.lifts A.C

set_option hygiene false in
/-- `hWc` abbreviates `WireCell.lifts_laws A.hC`. -/
scoped notation "hWc" => WireCell.lifts_laws A.hC

end SymPlGH.Evaluation.Odd.Record.Notation.Wc_hWc
