module

public import SymPlGH.Even.Direct.Core.CoreMapSigRoot
public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.EnvWordOffsets

/-!
# The offset of the enlarged root of a core in the expression with mirrors

Lemma 14.37 (the offset of a node is the number of word nodes before its first token), Lemma 14.37
(the enlarged recursion at the root of an island core), read along the embedding of a datum into the datum with
mirrors.

The embedding keeps the numbers of tokens and of word nodes of an expression, so at an environment of the tokens of the
mapped root of offset `0` the offset of a node reached from the root with its first token is the offset program at
that token (`RowVisitsAt.envOffProgram_run_mapSig`); the second arm of a reached core `cl ∘ U`, read in the walk with the
coupons mapped, sits at the offset program after the tokens of its closure (`CoreVisit.armCR_off_envOffP_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr length_tokens_mapSig nWord_mapSig)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {RT : RecordDatum L} {laws : RT.Laws}
  {M : MoritaLines RT laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (H' : Type) [Fintype H']
  [DecidableEq H'] (dE : ℕ)
  {L₁ : ExactFieldPresentation} {R : RecordDatum L₁} {H : Type} [Group H] {readers : Fin R₀.letters → ℕ} {dw : ℕ}
  {code : R.Perms ↪ Fin dw} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin dw) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R₀.signature.coupons → Bool} {island : CExpr R₀.signature → Bool}

/-- **The offset of a reached node is the offset program at its first token in the expression with mirrors**
(Lemma 14.37), at an environment of the tokens of the mapped root of offset `0`. -/
theorem RowVisitsAt.envOffProgram_run_mapSig {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) dw} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q)
    (e : EvenProg.WEnvL Tb Gl R₀.withMirrors H' dE)
    (he : e.1.1.1 = (CExpr.mapSig R₀.embedIdx v₀.node).tokens) (hoff₀ : v₀.off = 0) :
    (EvenProg.envOffProgram Tb LB Gl R₀.withMirrors H' dE).run (e, q) = v.off := by
  induction h with
  | root =>
      rw [EvenProg.envOffP_run, List.take_zero, hoff₀]
      rfl
  | compL _ _ _ ih => exact ih
  | @compR w f g q' hw hn _ ih =>
      obtain ⟨vb, hs⟩ := hw.subAt
      rw [hn] at hs
      have e₁ := EvenProg.envOffP_sub Tb LB Gl R₀.withMirrors H' dE e he
        (EvenProg.SubAt.mapSig R₀.embedIdx (EvenProg.SubAt.compL hs))
      have e₂ := (congrArg (fun k => (EvenProg.envOffProgram Tb LB Gl R₀.withMirrors H' dE).run (e, q' + k))
        (length_tokens_mapSig R₀.embedIdx f)).symm.trans e₁
      refine e₂.trans ?_
      rw [ih]
      exact congrArg (fun k => w.off + k) (nWord_mapSig R₀.embedIdx f)
  | tensorL _ _ ih => exact ih
  | @tensorR w f g q' hw hn ih =>
      obtain ⟨vb, hs⟩ := hw.subAt
      rw [hn] at hs
      have e₁ := EvenProg.envOffP_sub Tb LB Gl R₀.withMirrors H' dE e he
        (EvenProg.SubAt.mapSig R₀.embedIdx (EvenProg.SubAt.tens_l hs))
      have e₂ := (congrArg (fun k => (EvenProg.envOffProgram Tb LB Gl R₀.withMirrors H' dE).run (e, q' + k))
        (length_tokens_mapSig R₀.embedIdx f)).symm.trans e₁
      refine e₂.trans ?_
      rw [ih]
      exact congrArg (fun k => w.off + k) (nWord_mapSig R₀.embedIdx f)

/-- **The second arm of a reached core in the walk with mirrors sits after the tokens of its closure**
(Lemma 14.37): when the node `cl ∘ U` is reached from a root of offset `0` with its first token `q`, the
second arm of a visit at its offset, read with the coupons mapped, has the offset program at `q + |cl|` of an
environment of the tokens of the mapped root. -/
theorem CoreVisit.armCR_off_envOffP_mapSig {L₂ : ExactFieldPresentation} {R' : RecordDatum L₂} {H₂ : Type}
    [Group H₂] {readers' : Fin R₀.letters → ℕ} {d' : ℕ}
    {mv' : R'.Perms → H₂ → List (Σ a : Fin R₀.letters, Fin (readers' a)) →
      List (Σ a : Fin R₀.letters, Fin (readers' a))} {Z' : Type}
    (Wk : CoreWalk R' R₀.signature H₂ d' mv' Z') (w : CoreVisit.Of Wk)
    {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) dw} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) {cl U : CExpr R₀.signature}
    (hn : v.node = .comp cl U) (hw : w.row.off = v.off)
    (e : EvenProg.WEnvL Tb Gl R₀.withMirrors H' dE)
    (he : e.1.1.1 = (CExpr.mapSig R₀.embedIdx v₀.node).tokens) (hoff₀ : v₀.off = 0) :
    (CoreVisit.armCR (CoreWalk.mapSig R₀.embedIdx Wk) (CoreVisit.mapSig R₀.embedIdx Wk w)
      (CExpr.mapSig R₀.embedIdx cl) (CExpr.mapSig R₀.embedIdx U)).row.off =
      (EvenProg.envOffProgram Tb LB Gl R₀.withMirrors H' dE).run (e, q + cl.tokens.length) := by
  obtain ⟨vb, hs⟩ := h.subAt
  rw [hn] at hs
  have e₁ := EvenProg.envOffP_sub Tb LB Gl R₀.withMirrors H' dE e he
    (EvenProg.SubAt.mapSig R₀.embedIdx (EvenProg.SubAt.compL hs))
  have e₂ := (congrArg (fun k => (EvenProg.envOffProgram Tb LB Gl R₀.withMirrors H' dE).run (e, q + k))
    (length_tokens_mapSig R₀.embedIdx cl)).symm.trans e₁
  refine Eq.trans ?_ e₂.symm
  rw [RowVisitsAt.envOffProgram_run_mapSig Tb LB Gl H' dE h e he hoff₀, ← hw]
  rfl

end SymPlGH.Evaluation.Odd.Record
