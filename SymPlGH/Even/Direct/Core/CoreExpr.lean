module

public import SymPlGH.Even.Direct.Core.CoreCross

/-!
# Recipes as programs

Lemma 14.23 (an owner node carries a recipe over the addresses of the word
program). A recipe is encoded by its postfix serialization (`Expr.serialize`, `exprBits`), so a program that writes the
tokens of a recipe writes the recipe (`exprOfTokensProgram`), and its parts are read back as tokens (`exprTokensP`). The six
constructors of a recipe are programs on their parts (`exprCouponProgram`, `exprIdProgram`, `exprCupProgram`, `exprCapProgram`, `exprCompProgram`,
`exprTensorProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run)

/-- The encoding of the tokens of a recipe. -/
abbrev TokB : BitEncoding (List Token) := listBitEncoding tokenBits

/-- **The tokens of a recipe**, read off its code. -/
def exprTokensP : Program Expr (List Token) exprBits TokB :=
  Program.ofEncodedWord TokB (encodeAsBits exprBits) Expr.serialize fun _ => rfl

/-- Running the program `exprTokensP` on `e` returns `e.serialize`. -/
@[simp] theorem exprTokensP_run (e : Expr) : exprTokensP.run e = e.serialize := rfl

section Build

variable {I : Type} {eI : BitEncoding I}

/-- **A recipe written by its tokens.** -/
def exprOfTokensProgram (toks : Program I (List Token) eI TokB) (e : I → Expr) (h : ∀ i, toks.run i = (e i).serialize) :
    Program I Expr eI exprBits :=
  Program.ofEncodedWord exprBits ((encodeAsBits TokB).comp toks) e fun i => by
    simp only [Program.comp_run, encodeAsBits_run, h]
    rfl

/-- Under `h`, running the program `exprOfTokensProgram toks e h` on `i` returns `e i`. -/
@[simp] theorem exprOfTokensProgram_run (toks : Program I (List Token) eI TokB) (e : I → Expr)
    (h : ∀ i, toks.run i = (e i).serialize) (i : I) : (exprOfTokensProgram toks e h).run i = e i := rfl

/-- One token from its four fields. -/
def tokP (a b c d : Program I ℕ eI NB) : Program I Token eI tokenBits := a.fanout (b.fanout (c.fanout d))

/-- Running the program `tokP a b c d` on `i` returns `(a.run i, b.run i, c.run i, d.run i)`. -/
@[simp] theorem tokP_run (a b c d : Program I ℕ eI NB) (i : I) :
    (tokP a b c d).run i = (a.run i, b.run i, c.run i, d.run i) := rfl

/-- The coupon of a label from a source address to a target address. -/
def exprCouponProgram (l s t : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  exprOfTokensProgram (singleProgram (tokP (constant _ NB 0) l s t)) (fun i => .coupon (l.run i) (s.run i) (t.run i))
    fun i => by simp [Expr.serialize]

/-- Running the program `exprCouponProgram l s t` on `i` returns `.coupon (l.run i) (s.run i) (t.run i)`. -/
@[simp] theorem exprCouponProgram_run (l s t : Program I ℕ eI NB) (i : I) :
    (exprCouponProgram l s t).run i = .coupon (l.run i) (s.run i) (t.run i) := rfl

/-- The identity on the word at an address. -/
def exprIdProgram (w : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  exprOfTokensProgram (singleProgram (tokP (constant _ NB 1) w (constant _ NB 0) (constant _ NB 0))) (fun i => .identity (w.run i))
    fun i => by simp [Expr.serialize]

/-- Running the program `exprIdProgram w` on `i` returns `.identity (w.run i)`. -/
@[simp] theorem exprIdProgram_run (w : Program I ℕ eI NB) (i : I) : (exprIdProgram w).run i = .identity (w.run i) := rfl

/-- The cup on the word at an address. -/
def exprCupProgram (w : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  exprOfTokensProgram (singleProgram (tokP (constant _ NB 2) w (constant _ NB 0) (constant _ NB 0))) (fun i => .cup (w.run i))
    fun i => by simp [Expr.serialize]

/-- Running the program `exprCupProgram w` on `i` returns `.cup (w.run i)`. -/
@[simp] theorem exprCupProgram_run (w : Program I ℕ eI NB) (i : I) : (exprCupProgram w).run i = .cup (w.run i) := rfl

/-- The cap on the word at an address. -/
def exprCapProgram (w : Program I ℕ eI NB) : Program I Expr eI exprBits :=
  exprOfTokensProgram (singleProgram (tokP (constant _ NB 3) w (constant _ NB 0) (constant _ NB 0))) (fun i => .cap (w.run i))
    fun i => by simp [Expr.serialize]

/-- Running the program `exprCapProgram w` on `i` returns `.cap (w.run i)`. -/
@[simp] theorem exprCapProgram_run (w : Program I ℕ eI NB) (i : I) : (exprCapProgram w).run i = .cap (w.run i) := rfl

/-- The composite of two recipes, the first first. -/
def exprCompProgram (f g : Program I Expr eI exprBits) : Program I Expr eI exprBits :=
  exprOfTokensProgram (appP (appP (exprTokensP.comp f) (exprTokensP.comp g)) (constant _ TokB [(4, 0, 0, 0)]))
    (fun i => .comp (f.run i) (g.run i)) fun i => by simp [Expr.serialize]

/-- Running the program `exprCompProgram f g` on `i` returns `.comp (f.run i) (g.run i)`. -/
@[simp] theorem exprCompProgram_run (f g : Program I Expr eI exprBits) (i : I) :
    (exprCompProgram f g).run i = .comp (f.run i) (g.run i) := rfl

/-- The tensor product of two recipes. -/
def exprTensorProgram (f g : Program I Expr eI exprBits) : Program I Expr eI exprBits :=
  exprOfTokensProgram (appP (appP (exprTokensP.comp f) (exprTokensP.comp g)) (constant _ TokB [(5, 0, 0, 0)]))
    (fun i => .tensor (f.run i) (g.run i)) fun i => by simp [Expr.serialize]

/-- Running the program `exprTensorProgram f g` on `i` returns `.tensor (f.run i) (g.run i)`. -/
@[simp] theorem exprTensorProgram_run (f g : Program I Expr eI exprBits) (i : I) :
    (exprTensorProgram f g).run i = .tensor (f.run i) (g.run i) := rfl

end Build

end SymPlGH.Record.Direct.CoreProg
