module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710ProjectiveMenu
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryActualSubstitution

/-!
# The projective zero-menu target uses only original right labels

The five-label query target has the exceptional ternary at label zero
and four unary labels, the last of which repeats the zero unary. Each
unary is exactly one of three original named right rows, including its
projective scalar. Appending the ternary table to the original right
language therefore covers every target label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem

/-- The original right CSP language with one exceptional ordered table. -/
def caiFuCor710NamedAmbientLanguage
    (P : Presentation 2) {arity : ℕ}
    (table : (Fin arity → Fin 2) → P.K) : WeightedLanguage P.K 2 :=
  languageOfList (P.palette.right ++ [⟨arity, table⟩])

end SymPlGH.Bridge
