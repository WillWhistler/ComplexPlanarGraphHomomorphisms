/-
Extracted from `planar-homomorphisms-lean/PlanarHom/OracleSubstitution.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
The source machine is separated from its call-loop and cost proofs.
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleSubstitutionStackUpdates
public import PlanarHom.OracleAccounting

@[expose] public section

namespace PlanarHom.OracleSubstitution
noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition

theorem callerStmt_correct (a b : FinTM2) (q : a.Stmt) (v : a.σ)
    (A : ∀ k, List (a.Γ k)) :
    stepAux (callerStmt a b q) ((v,b.initialState),none) (store a b A (fun _=>[]) []) =
      idle a b (stepAux q v A) := by
  let e := callerEmbedding a b
  have hs : e.RepresentsEmpty A (store a b A (fun _=>[]) []) := by
    constructor
    · intro k; change A k = (A k).map id; simp
    · intro k hk
      cases k with
      | inl k => exact False.elim (hk k rfl)
      | inr k => cases k <;> rfl
  have h := liftStmt_correct_empty e (caller (a:=a) (b:=b)) q v (b.initialState,(none : Option Bool))
    A (store a b A (fun _=>[]) []) hs
  change stepAux (renameState (callerState a b) (liftStmt e caller q))
    ((callerState a b) (v,(b.initialState,none))) _ = _
  rw [renameState_correct]
  apply cfg_ext
  · exact h.1.1
  · exact congrArg (callerState a b) h.1.2.1
  · funext k
    cases k with
    | inl k =>
      have hh := h.2.1 k
      change _ = List.map id _ at hh
      simpa [id, renameCfgState, idle, store, e, callerEmbedding] using hh
    | inr k =>
      have ht := h.2.2 (.inr k) (by intro j; simp [e, callerEmbedding])
      cases k <;> exact ht

theorem calleeStmt_correct (a b : FinTM2) (next : a.Λ) (q : b.Stmt)
    (v : a.σ) (w : b.σ) (A : ∀ k, List (a.Γ k)) (B : ∀ k, List (b.Γ k)) :
    stepAux (calleeStmt a b next q) ((v,w),none) (store a b A B []) =
      active a b next v A (stepAux q w B) := by
  let e := calleeEmbedding a b
  have hs : e.Represents B (store a b A B []) := by
    intro k; change B k = (B k).map id; simp
  have h := liftStmt_correct e (callee (a:=a) next) q w (v,(none : Option Bool)) B (store a b A B []) hs
  unfold calleeStmt
  rw [redirectHalt_correct]
  change continueCfg _ (stepAux (renameState (calleeState a b) (liftStmt e (callee next) q))
    ((calleeState a b) (w,(v,none))) _) = _
  rw [renameState_correct]
  apply cfg_ext
  · exact congrArg (fun l => l.or (some (phase .drain next))) h.1
  · exact congrArg (calleeState a b) h.2.1
  · funext k
    cases k with
    | inl k =>
      exact liftStmt_untouched e (callee next) q (w,(v,none)) _ (.inl k)
        (by intro j; simp [e, calleeEmbedding])
    | inr k =>
      cases k with
      | inl k =>
        have hh := h.2.2 k
        change _ = List.map id _ at hh
        change (stepAux (liftStmt e (callee next) q) (w,(v,none))
          (store a b A B [])).stk (e.index k) = (stepAux q w B).stk k
        exact hh.trans (List.map_id _)
      | inr u =>
        exact liftStmt_untouched e (callee next) q (w,(v,none)) _ (.inr (.inr u))
          (by intro j; change Sum.inr (Sum.inr u) ≠ Sum.inr (Sum.inl j); simp)


def program (m : OracleTM2) (g : TM2ComputableAux Bool Bool) :
    Label m.core.tm g.tm → Stmt (Alphabet m.core.tm g.tm) (Label m.core.tm g.tm)
      (State m.core.tm g.tm)
  | .inl l => match m.request l with
    | none => callerStmt m.core.tm g.tm (m.core.tm.m l)
    | some next => .goto (fun _ => phase .save next)
  | .inr (.inl (.save,next)) => transferStmt (.inl m.queryStack) temp m.queryAlphabet id
      (phase .save next) (phase .copy next)
  | .inr (.inl (.copy,next)) => transfer₂Stmt temp (.inl m.queryStack) (.inr (.inl g.tm.k₀))
      id m.queryAlphabet.symm g.inputAlphabet.symm (phase .copy next) (phase .clear next)
  | .inr (.inl (.clear,next)) => clearStmt (.inl m.answerStack)
      (phase .clear next) (callee next g.tm.main)
  | .inr (.inl (.drain,next)) => transferStmt (.inr (.inl g.tm.k₁)) temp g.outputAlphabet id
      (phase .drain next) (phase .restore next)
  | .inr (.inl (.restore,next)) => transferStmt temp (.inl m.answerStack) id m.answerAlphabet.symm
      (phase .restore next) (caller next)
  | .inr (.inr (next,l)) => calleeStmt m.core.tm g.tm next (g.tm.m l)

/-- An explicit finite-control ordinary machine implementing every oracle call. -/
noncomputable def machine (m : OracleTM2) (g : TM2ComputableAux Bool Bool) : FinTM2 := by
  letI := m.core.tm.kFin
  letI := g.tm.kFin
  letI := m.core.tm.ΛFin
  letI := g.tm.ΛFin
  letI := m.core.tm.σFin
  letI := g.tm.σFin
  letI := m.core.tm.Γk₀Fin
  exact {
    K := Bank m.core.tm g.tm
    Γ := Alphabet m.core.tm g.tm
    k₀ := .inl m.core.tm.k₀
    k₁ := .inl m.core.tm.k₁
    Λ := Label m.core.tm g.tm
    main := caller m.core.tm.main
    σ := State m.core.tm g.tm
    initialState := ((m.core.tm.initialState,g.tm.initialState),none)
    Γk₀Fin := m.core.tm.Γk₀Fin
    m := program m g }

variable (m : OracleTM2) (g : TM2ComputableAux Bool Bool)

theorem ordinary_step (c d : m.Cfg) (hn : m.continuation c = none)
    (hs : m.core.tm.step c = some d) :
    (machine m g).step (idle m.core.tm g.tm c) = some (idle m.core.tm g.tm d) := by
  rcases c with ⟨l,v,S⟩
  cases l with
  | none => simp [FinTM2.step,step] at hs
  | some l =>
    change m.request l = none at hn
    simp only [FinTM2.step,step] at hs
    have hd : stepAux (m.core.tm.m l) v S = d := Option.some.inj hs
    subst d
    change some (stepAux (program m g (caller l))
      ((v,g.tm.initialState),none) (store m.core.tm g.tm S (fun _=>[]) [])) = _
    rw [show program m g (caller l) = callerStmt m.core.tm g.tm (m.core.tm.m l) by
      simp [program,caller,hn]]
    exact congrArg some (callerStmt_correct m.core.tm g.tm (m.core.tm.m l) v S)

theorem callee_step (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (S : ∀ k, List (m.core.tm.Γ k)) (c d : g.tm.Cfg) (hs : g.tm.step c = some d) :
    (machine m g).step (active m.core.tm g.tm next v S c) =
      some (active m.core.tm g.tm next v S d) := by
  rcases c with ⟨l,w,B⟩
  cases l with
  | none => simp [FinTM2.step,step] at hs
  | some l =>
    simp only [FinTM2.step,step] at hs
    have hd : stepAux (g.tm.m l) w B = d := Option.some.inj hs
    subst d
    change some (stepAux (calleeStmt m.core.tm g.tm next (g.tm.m l))
      ((v,w),none) (store m.core.tm g.tm S B [])) = _
    exact congrArg some (calleeStmt_correct m.core.tm g.tm next (g.tm.m l) v w S B)

/-- Runs of the supplied callee are embedded transition for transition while
all suspended caller stacks and its finite state are unchanged. -/
theorem callee_run (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (S : ∀ k, List (m.core.tm.Γ k)) (c d : g.tm.Cfg) (n : ℕ)
    (hs : (fun x : Option g.tm.Cfg => x.bind g.tm.step)^[n] (some c) = some d) :
    (fun x : Option (machine m g).Cfg => x.bind (machine m g).step)^[n]
      (some (active m.core.tm g.tm next v S c)) =
        some (active m.core.tm g.tm next v S d) := by
  obtain ⟨e,he,hr⟩ := simulate_iterations g.tm.step (machine m g).step
    (fun c e => e = active m.core.tm g.tm next v S c)
    (by intro c d e hs he; subst e; exact ⟨_,callee_step m g next v S c d hs,rfl⟩)
    c d (active m.core.tm g.tm next v S c) n hs rfl
  subst e
  exact he


end
end PlanarHom.OracleSubstitution
