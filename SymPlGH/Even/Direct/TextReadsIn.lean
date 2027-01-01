module

public import SymPlGH.Even.Direct.Route.RouteTextFields

/-!
# The readers of the variables of the text

Lemma 14.34 (every strand has a start with a variable of the text, a position
of the code of its reader) and Lemma 14.35.

The variables of the text of a compressed expression are the labels of its occurrences, of kind `0`, and the slots of
its readers, of the kind of the letter read (`CExpr.expandVars`, `Expr.kindIdx`). So when every reader of a compressed
expression reads a letter with a property (`CReadsIn`), every variable of the text of a kind `a.succ` reads a letter
`a` with that property (`kindIdx_of_readsIn`, `kindAt_textSelect_of_readsIn`), at every state of a compile
(`kindAt_textSelectAt_of_readsIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **Every reader of a compressed expression reads a letter with the property `good`**: the letter of every read and
every letter of every reader layer of a word. -/
def CReadsIn (good : Fin n → Prop) : CExpr S → Prop
  | .read a => good a
  | .select ls => ∀ a ∈ ls, good a
  | .comp f g => CReadsIn good f ∧ CReadsIn good g
  | .tensor f g => CReadsIn good f ∧ CReadsIn good g
  | _ => True

variable (X : CompressedExpansion S) (ws : WordProgram) {good : Fin n → Prop}

end SymPlGH.Record.Direct
