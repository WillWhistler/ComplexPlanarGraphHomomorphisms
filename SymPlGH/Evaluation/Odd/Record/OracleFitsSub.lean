module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkRecs
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeIsland

/-!
# The oracle fits every subterm at its word offset

Section 14 (the word nodes of the postfix tokens, the values of the oracle at their offsets).

The oracle fits a composite or a tensor product at an offset exactly when it fits the first factor there and the second
after the word nodes of the first (`OracleFits`). So an oracle fitting an expression at the offset `0` fits every
subterm at the number of word tokens before its first token (`oracleFits_of_subAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {wp : CExpr R₀.signature → List ℕ} {A : SelAlg R}
  {O : ℕ → A.Sel} {Q : CExpr R₀.signature → A.Sel → Prop} {c : CExpr R₀.signature}

/-- **The oracle fits every subterm at its word offset** (Lemma 14.37): fitting the expression at
`0`, it fits the subterm
whose first token is at `q` at the number of word tokens before `q`. -/
theorem oracleFits_of_subAt (h : OracleFits wp A O Q c 0) {s : CExpr R₀.signature} {q v : ℕ}
    (hs : SubAt c 0 0 s q v) : OracleFits wp A O Q s ((c.tokens.take q).map wordInd).sum := by
  induction hs with
  | refl => simpa using h
  | compL hs ih => exact ih.1
  | @compR f g q' v' hs ih =>
      obtain ⟨pre, post, hc, hl⟩ := toks_decomp c hs
      have e : (c.tokens.take (q' + f.tokens.length)).map wordInd =
          (c.tokens.take q').map wordInd ++ f.tokens.map wordInd := by
        rw [hc, ← hl]
        simp [CExpr.tokens, List.take_append, List.append_assoc]
      rw [e, List.sum_append, ← nWord_tokens]
      exact ih.2
  | tens_l hs ih => exact ih.1
  | @tens_r f g q' v' hs ih =>
      obtain ⟨pre, post, hc, hl⟩ := toks_decomp c hs
      have e : (c.tokens.take (q' + f.tokens.length)).map wordInd =
          (c.tokens.take q').map wordInd ++ f.tokens.map wordInd := by
        rw [hc, ← hl]
        simp [CExpr.tokens, List.take_append, List.append_assoc]
      rw [e, List.sum_append, ← nWord_tokens]
      exact ih.2

end SymPlGH.Evaluation.Odd.Record.EvenProg
