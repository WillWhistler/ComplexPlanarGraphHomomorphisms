module

public import SymPlGH.Even.Direct.RecipeAnchorsCompose

/-!
# The dead inputs of a recipe

Lemma 14.34 (a strand ends at a leg of a bounded coupon that is not a
continuation, or at a current argument of a transport) and Lemma 14.34 (every strand has a
chosen start).

A table of list `1` continues some of its input letters by its outputs. An input letter that no output continues and
that is not the current argument of a transport ends its strand inside the table (`Expr.DeadIn`: the inner end of such
a letter, read at the coupon itself, so the notion is local to the coupon). A strand off the rails never joins two such
ends (`Expr.DeadOK`), over every spelling of the recipe reading distinct addresses (`Expr.DeadRecipe`), at every owner
of a state (`DeadShapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
  (tl : ℕ)

/-- **A dead input end** (Section 14): the inner end of an input letter of a table of list `1`, joined by no output of
the table, and not the current argument of a transport. The join is read at the coupon itself. -/
def DeadIn (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  ∃ c ∈ recipeTriples r, listOne c.1 = true ∧ e.1.1 = c.2.1 ∧ e.1.2 < (ws.word c.2.1).length ∧ e.2 = true ∧
    joinPartner ws listOne tsrc (.coupon c.1 c.2.1 c.2.2) e = none ∧
    ¬ (c.1 = tl ∧ e.1.2 + 1 = (ws.word c.2.1).length)

/-- **No strand off the rails joins two dead input ends** (Lemma 14.34). -/
def DeadOK (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ e, DeadIn ws listOne tsrc tl r e → OffRails ws listOne tsrc rail r e →
    ∀ e', joinPartner ws listOne tsrc r e' = none → EndLinked ws listOne tsrc r e e' → e' ≠ e →
      ¬ DeadIn ws listOne tsrc tl r e'

/-- **No strand off the rails joins two dead input ends, over every spelling**: every spelling of the recipe reading
distinct addresses, typed, whose tables continue every letter once and continue their letters. -/
def DeadRecipe (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ ws' r', WordsRel ws ws' r r' → r'.addresses.Nodup → r'.TablesOnce ws' listOne tsrc → r'.Typed ws' →
    TablesContinue ws' listOne tsrc r' → DeadOK ws' listOne tsrc rail tl r'

end Expr

/-- **No owner of a state joins two dead input ends by a strand off the rails** (Lemma 14.34), over every
spelling of the owner. -/
def DeadShapes (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (tl : ℕ)
    (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → Expr.DeadRecipe p.1.1 listOne tsrc rail tl r

end SymPlGH.Record.Direct
