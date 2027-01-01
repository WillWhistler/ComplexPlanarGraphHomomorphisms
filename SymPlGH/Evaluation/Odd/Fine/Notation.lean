module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Fine`

Notations that several files of `SymPlGH/Evaluation/Odd/Fine` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where it
declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Notation.C₀_C₁

set_option hygiene false in
/-- `C₀` abbreviates `Fin.natAdd m (0 : Fin 2)`. -/
scoped notation "C₀" => Fin.natAdd m (0 : Fin 2)

set_option hygiene false in
/-- `C₁` abbreviates `Fin.natAdd m (1 : Fin 2)`. -/
scoped notation "C₁" => Fin.natAdd m (1 : Fin 2)

end SymPlGH.Evaluation.Odd.Notation.C₀_C₁
