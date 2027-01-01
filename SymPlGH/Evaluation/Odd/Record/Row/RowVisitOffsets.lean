module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.EnvWordOffsets
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkRecs

/-!
# The word offsets of the nodes reached by a walk

Lemma 14.34 (the offset of a node is the number of word nodes before its first token).

A node reached from a root with its first token (`RowVisitsAt`) has the offset of the root followed by the word nodes
of the tokens of the root before its first token (`RowVisitsAt.off_tokens`): the first arms keep the offset and the
first token, the second arms add the word nodes and the tokens of the first arms, which are the tokens of the root
after the first token of the node (`wordSum_take_arm`). At an environment of the tokens of the root of offset `0` the
offset of a reached node is the offset program at its first token (`RowVisitsAt.envOffP_run`), and the offset of the
second arm of a composite node is the offset program after the tokens of its first arm
(`RowVisitsAt.envOffProgram_run_compR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open EvenProg (SubAt wordInd nWord_tokens)

section Offsets

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The word nodes of the tokens of an expression before the end of the first arm of a subterm**: those before the
subterm and those of the first arm. -/
theorem wordSum_take_arm {c s f : CExpr R₀.signature} {q vb : ℕ} (hs : SubAt c 0 0 s q vb)
    (hf : ∃ rest, s.tokens = f.tokens ++ rest) :
    ((c.tokens.take (q + f.tokens.length)).map wordInd).sum = ((c.tokens.take q).map wordInd).sum + nWord f := by
  obtain ⟨pre, post, hc, hl⟩ := EvenProg.toks_decomp c hs
  obtain ⟨rest, hr⟩ := hf
  have e : c.tokens = (pre ++ f.tokens) ++ (rest ++ post) := by rw [hc, hr]; simp
  have h₁ : ((pre ++ f.tokens) ++ (rest ++ post)).take (q + f.tokens.length) = pre ++ f.tokens :=
    List.take_left' (by simp [hl])
  have h₂ : ((pre ++ f.tokens) ++ (rest ++ post)).take q = pre := by
    rw [List.append_assoc]
    exact List.take_left' hl
  rw [e, h₁, h₂, nWord_tokens, List.map_append, List.sum_append]

variable {H : Type} [Group H] {R : RecordDatum L} {readers : Fin R₀.letters → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R₀.signature.coupons → Bool} {island : CExpr R₀.signature → Bool}

/-- **The offset of a reached node** (Lemma 14.37): the offset of the root and the word nodes of the tokens of the root
before the first token of the node. -/
theorem RowVisitsAt.off_tokens {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) :
    v.off = v₀.off + ((v₀.node.tokens.take q).map wordInd).sum := by
  induction h with
  | root => simp
  | compL _ _ _ ih => exact ih
  | @compR w f g q' hw hn _ ih =>
      obtain ⟨vb, hs⟩ := hw.subAt
      rw [hn] at hs
      show w.off + nWord f = _
      rw [ih, wordSum_take_arm hs ⟨g.tokens ++ [SymPlGH.Record.Direct.compTok], by simp [CExpr.tokens]⟩]
      omega
  | tensorL _ _ ih => exact ih
  | @tensorR w f g q' hw hn ih =>
      obtain ⟨vb, hs⟩ := hw.subAt
      rw [hn] at hs
      show w.off + nWord f = _
      rw [ih, wordSum_take_arm hs ⟨g.tokens ++ [SymPlGH.Record.Direct.tensTok], by simp [CExpr.tokens]⟩]
      omega

end Offsets

section EnvOffsets

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {RT : RecordDatum L} {laws : RT.Laws}
  {M : MoritaLines RT laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (H : Type) [Group H] [Fintype H]
  [DecidableEq H] (d : ℕ)
  {readers : Fin R₀.letters → ℕ} {R : RecordDatum L} {dw : ℕ}
  {code : R.Perms ↪ Fin dw} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr R₀.signature → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin dw) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R₀.signature.coupons → Bool} {island : CExpr R₀.signature → Bool}

/-- **The offset of a reached node is the offset program at its first token**, at an environment of the tokens of a
root of offset `0`. -/
theorem RowVisitsAt.envOffP_run {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) dw} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) (e : EvenProg.WEnvL Tb Gl R₀ H d)
    (he : e.1.1.1 = v₀.node.tokens) (hoff₀ : v₀.off = 0) :
    (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q) = v.off := by
  rw [EvenProg.envOffP_run, he, h.off_tokens, hoff₀, Nat.zero_add]

/-- **The offset of the second arm of a reached composite node** is the offset program after the tokens of its first
arm, at an environment of the tokens of a root of offset `0`. -/
theorem RowVisitsAt.envOffProgram_run_compR {v₀ v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) dw} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) {f g : CExpr R₀.signature}
    (hn : v.node = .comp f g) (e : EvenProg.WEnvL Tb Gl R₀ H d) (he : e.1.1.1 = v₀.node.tokens)
    (hoff₀ : v₀.off = 0) :
    (EvenProg.envOffProgram Tb LB Gl R₀ H d).run (e, q + f.tokens.length) = v.off + nWord f := by
  obtain ⟨vb, hs⟩ := h.subAt
  rw [hn] at hs
  rw [EvenProg.envOffP_run, he, wordSum_take_arm hs ⟨g.tokens ++ [SymPlGH.Record.Direct.compTok],
    by simp [CExpr.tokens]⟩, h.off_tokens, hoff₀, Nat.zero_add]

end EnvOffsets

end SymPlGH.Evaluation.Odd.Record
