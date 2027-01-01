module

/-!
# Shared notations of `SymPlGH/Decision/Compile/Bal/Univ`

Notations that several files of `SymPlGH/Decision/Compile/Bal/Univ` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Decision.Compile.Bal.Model.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place
where it declared them.
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.Model.Notation.W

set_option hygiene false in
/-- `W⟨ X ⟩` abbreviates `SymCat.ofWord (genSpaces M.d Dt.gens) (X : Word s.Sym)`. -/
scoped notation "W⟨" X "⟩" => SymCat.ofWord (genSpaces M.d Dt.gens) (X : Word s.Sym)

end SymPlGH.Decision.Compile.Bal.Model.Notation.W

namespace SymPlGH.Decision.Compile.Bal.Model.Notation.dG

set_option hygiene false in
/-- `dG` abbreviates `SymCat.dagger (genSpaces M.d Dt.gens)`. -/
scoped notation "dG" => SymCat.dagger (genSpaces M.d Dt.gens)

end SymPlGH.Decision.Compile.Bal.Model.Notation.dG
