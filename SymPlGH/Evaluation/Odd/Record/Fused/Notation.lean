module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Fused`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Fused` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.ResolvedChargedData.Notation`; a file opens with `open scoped` exactly the ones it
uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.ResolvedChargedData.Notation.I

set_option hygiene false in
/-- `I` abbreviates `X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws`. -/
scoped notation "I" => X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws

end SymPlGH.Evaluation.Odd.Record.ResolvedChargedData.Notation.I
