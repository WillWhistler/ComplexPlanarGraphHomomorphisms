module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeIsland

/-!
# The offsets of the word nodes at the tokens of the environment of the walk

Lemmas 14.36 and 14.37: the word nodes of a text read the oracle in the order of their
tokens, so the offset of a subterm in the oracle is the number of word tokens before its first token. On the environment
of the walk at the lifts this is a program of the position (`envOffProgram`, `envOffP_run`); after the tokens of a subterm the
offset grows by the number of its word nodes (`envOffP_sub`), so the second arm of a composite or a tensor product sits
at the offset of the first arm plus its word nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits)
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Fintype H] [DecidableEq H] (d : ℕ)

/-- **The offset of the word nodes before a token, as a program** on the environment of the walk at the lifts: the
number of word tokens before the position. -/
def envOffProgram : Program (WEnvL T Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits T LB Gl R₀ H d) NB) NB :=
  naturalListSum.comp ((mapFramedList wordIndProgram).comp ((takeFramedList _).comp
    ((projectSecond _ _).fanout ((elToks T LB Gl R₀ H d).comp (projectFirst _ _)))))

/-- The offset program returns the offsets of the word nodes among the first `q` tokens of the environment. -/
theorem envOffP_run (e : WEnvL T Gl R₀ H d) (q : ℕ) :
    (envOffProgram T LB Gl R₀ H d).run (e, q) = ((e.1.1.1.take q).map wordInd).sum := by
  have h : wordIndProgram.run = wordInd := funext wordIndProgram_run
  simp [envOffProgram, h]

/-- **After the tokens of a subterm the offset grows by its word nodes** (Lemma 14.37): at an
environment of the tokens of
an expression, from the first token of a subterm to the token after it. -/
theorem envOffP_sub {c : CExpr R₀.signature} (e : WEnvL T Gl R₀ H d) (he : e.1.1.1 = c.tokens) {s : CExpr R₀.signature}
    {q v : ℕ} (hs : SubAt c 0 0 s q v) :
    (envOffProgram T LB Gl R₀ H d).run (e, q + s.tokens.length) = (envOffProgram T LB Gl R₀ H d).run (e, q) + nWord s := by
  obtain ⟨pre, post, hc, hl⟩ := toks_decomp c hs
  have h₁ : (pre ++ s.tokens ++ post).take (pre.length + s.tokens.length) = pre ++ s.tokens :=
    List.take_left' (by simp)
  have h₂ : (pre ++ s.tokens ++ post).take pre.length = pre := by
    rw [List.append_assoc]
    exact List.take_left' rfl
  rw [envOffP_run, envOffP_run, he, hc, nWord_tokens, ← hl, h₁, h₂, List.map_append, List.sum_append]

end SymPlGH.Evaluation.Odd.Record.EvenProg
