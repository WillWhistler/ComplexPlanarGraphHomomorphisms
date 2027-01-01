module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Evaluation.Odd.Record.OracleFitsSub

/-!
# The oracle fits every reached visit of a core at the route

Lemma 14.37 (the visits of the walk of a core at their word offsets).

A visit reached in the walk of a core is a subterm of the expression at the number of word tokens before its first
token (`coreReached_off`), and an oracle fitting the expression fits every subterm there (`oracleFits_of_subAt`). So an
oracle fitting the expression fits every reached visit at its offset (`coreReached_oracleFits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
  {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
  {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
  {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {N qz : ℕ} {Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)} {Ev : CoreEval Wk M' hsize' Λ' val'}
  {leafL : ℕ → Bool} {nC : ℕ} {carries : Fin R₀.signature.coupons → Bool}

/-- **The oracle fits every reached visit of a core at its offset** (Lemma 14.37): when the root of the walk
of the core is a subterm of the expression at the offset of its first token, an oracle fitting the expression at `0`
fits every visit reached in the walk at its offset. -/
theorem coreReached_oracleFits
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {p₀ p : CoreVisit.Of Wk × ℕ × ℕ} (hv : CoreReachedAt Wk Ev leafL nC carries p₀ p)
    (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoff₀ : p₀.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p₀.2.1)) {R'' : RecordDatum L}
    {wp : CExpr R₀.signature → List ℕ} {A : SelAlg R''} {O : ℕ → A.Sel} {Q : CExpr R₀.signature → A.Sel → Prop}
    (hfit : OracleFits wp A O Q c 0) : OracleFits wp A O Q p.1.row.node p.1.row.off := by
  have htoks : e.1.1.1 = c.tokens := by rw [← he, envLP_run]
  obtain ⟨⟨vv, hs⟩, hoff⟩ := coreReached_off Wk Ev leafL nC carries he hv h₀ hoff₀
  rw [hoff, envOffP_run, htoks]
  exact oracleFits_of_subAt hfit hs

end SymPlGH.Evaluation.Odd.Record.EvenProg
