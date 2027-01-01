/-
Copied from `planar-homomorphisms-lean/PlanarHom/OracleReductionComposition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleSubstitution
public import PlanarHom.OracleRunAccounting
public import PlanarHom.RelationalStackTransfer

/-!
# Composition of actual oracle reductions

The ordinary call protocol is reused, but callee query labels remain real oracle
instructions. Complete nested transcripts and their promise validity are retained.
-/

@[expose] public section

namespace PlanarHom.OracleReductionComposition

noncomputable section

open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleSubstitution

/-- Only the callee bank can issue an external oracle query. Caller requests are
implemented by the already-verified finite-control subroutine protocol. -/
def composeMachine (m g : OracleTM2) : OracleTM2 where
  core := {
    tm := OracleSubstitution.machine m g.core
    inputAlphabet := m.core.inputAlphabet
    outputAlphabet := m.core.outputAlphabet }
  finiteAlphabet := @OracleSubstitution.alphabetFintype m g.core g.finiteAlphabet
  queryStack := .inr (.inl g.queryStack)
  answerStack := .inr (.inl g.answerStack)
  queryAlphabet := g.queryAlphabet
  answerAlphabet := g.answerAlphabet
  request
    | .inr (.inr (next,l)) => (g.request l).map (callee next)
    | _ => none

variable (m g : OracleTM2) (oracle : Bits → Bits)

abbrev Pure (c d : (composeMachine m g).Cfg) (n : ℕ) : Prop :=
  (composeMachine m g).Run oracle c d n n []

theorem pure_trans {c d e : (composeMachine m g).Cfg} {n t : ℕ}
    (h : Pure m g oracle c d n) (h' : Pure m g oracle d e t) :
    Pure m g oracle c e (n+t) := by
  simpa only [List.nil_append] using h.trans h'

theorem pure_step (l : (composeMachine m g).core.tm.Λ)
    (hn : (composeMachine m g).request l = none)
    (v : (composeMachine m g).core.tm.σ) (S : ∀ k,List ((composeMachine m g).core.tm.Γ k)) :
    Pure m g oracle ⟨some l,v,S⟩
      (stepAux ((composeMachine m g).core.tm.m l) v S) 1 :=
  OracleTM2.Run.ordinary hn rfl (OracleTM2.Run.refl _)

theorem idle_continuation (c : m.Cfg) :
    (composeMachine m g).continuation (idle m.core.tm g.core.tm c) = none := by
  cases h : c.l <;> simp [OracleTM2.continuation,idle,h,caller,composeMachine, Option.bind]

theorem ordinary_run (c d : m.Cfg) (hn : m.continuation c = none)
    (hs : m.core.tm.step c = some d) :
    Pure m g oracle (idle m.core.tm g.core.tm c) (idle m.core.tm g.core.tm d) 1 :=
  OracleTM2.Run.ordinary (idle_continuation m g c)
    (OracleSubstitution.ordinary_step m g.core c d hn hs) (OracleTM2.Run.refl _)

theorem active_continuation (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (c : g.Cfg) :
    (composeMachine m g).continuation (active m.core.tm g.core.tm next v A c) =
      (g.continuation c).map (callee next) := by
  cases h : c.l <;> simp [OracleTM2.continuation,active,h,callee,phase,composeMachine, Option.bind]
  all_goals rfl

theorem active_queryWord (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (c : g.Cfg) :
    (composeMachine m g).queryWord (active m.core.tm g.core.tm next v A c) = g.queryWord c := rfl

theorem active_answer (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (c : g.Cfg) (nextg : g.core.tm.Λ) :
    (composeMachine m g).answerCfg oracle (active m.core.tm g.core.tm next v A c)
      (callee next nextg) =
      active m.core.tm g.core.tm next v A (g.answerCfg oracle c nextg) := by
  apply OracleSubstitution.cfg_ext
  · rfl
  · rfl
  · exact store_update_right m.core.tm g.core.tm A c.stk [] g.answerStack _

/-- Every callee transition, including each genuine nested query and its full
communication charge, is preserved exactly inside the suspended caller. -/
theorem lift_callee_run (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) {c d : g.Cfg} {steps cost : ℕ}
    {qs : OracleTM2.Transcript} (hr : g.Run oracle c d steps cost qs) :
    (composeMachine m g).Run oracle (active m.core.tm g.core.tm next v A c)
      (active m.core.tm g.core.tm next v A d) steps cost qs := by
  induction hr with
  | refl c => exact OracleTM2.Run.refl _
  | @ordinary c d e steps cost qs hn ht hr ih =>
    exact OracleTM2.Run.ordinary (by rw [active_continuation,hn]; rfl)
      (OracleSubstitution.callee_step m g.core next v A c d ht) ih
  | @query c e steps cost qs nextg hq hr ih =>
    rw [←active_answer m g oracle next v A c nextg] at ih
    exact OracleTM2.Run.query (callee next nextg)
      (by rw [active_continuation,hq]; rfl) ih

theorem entry_run' (c : m.Cfg) (next : m.core.tm.Λ)
    (hq : m.continuation c = some next) :
    Pure m g oracle (idle m.core.tm g.core.tm c)
      (stage m g.core .save next c.var c.stk (fun _=>[]) []) 1 :=
  OracleTM2.Run.ordinary (idle_continuation m g c)
    (OracleSubstitution.entry_run m g.core c next hq) (OracleTM2.Run.refl _)

theorem save_protocol (next : m.core.tm.Λ) (v : m.core.tm.σ) (A : ∀ k,List (m.core.tm.Γ k)) :
    Pure m g oracle (stage m g.core .save next v A (fun _=>[]) [])
      (stage m g.core .copy next v (Function.update A m.queryStack []) (fun _=>[])
        ((A m.queryStack).map m.queryAlphabet).reverse) ((A m.queryStack).length+1) := by
  have h := transfer_rel (Pure m g oracle) (@pure_trans m g oracle)
    (.inl m.queryStack) temp (by intro h; cases h) m.queryAlphabet id
    (phase .save next) (phase .copy next)
    (fun v r S => pure_step m g oracle (phase .save next) rfl (v,r) S)
    (v,g.core.tm.initialState) none (store m.core.tm g.core.tm A (fun _=>[]) [])
  have hs : transferStore (.inl m.queryStack) temp (id ∘ ⇑m.queryAlphabet)
      (store m.core.tm g.core.tm A (fun _ => []) []) =
      store m.core.tm g.core.tm (Function.update A m.queryStack []) (fun _ => [])
        ((A m.queryStack).map m.queryAlphabet).reverse := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.queryStack
      · subst j; simp [transferStore, store, Function.update, temp]
      · simp [transferStore, store, Function.update, temp, hj]
    | inr j =>
      cases j with
      | inl j => simp [transferStore, store, Function.update, temp]
      | inr u =>
        cases u
        simp [transferStore, store, Function.update, temp]
        exact List.append_nil _
  have hcfg :
      (⟨some (phase .copy next), ((v, g.core.tm.initialState), none),
        transferStore (.inl m.queryStack) temp (id ∘ ⇑m.queryAlphabet)
          (store m.core.tm g.core.tm A (fun _ => []) [])⟩ : (composeMachine m g).Cfg) =
      stage m g.core .copy next v (Function.update A m.queryStack []) (fun _ => [])
        ((A m.queryStack).map m.queryAlphabet).reverse := by
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · exact hs
  change Pure m g oracle (stage m g.core .save next v A (fun _ => []) [])
    (⟨some (phase .copy next), ((v, g.core.tm.initialState), none),
      transferStore (.inl m.queryStack) temp (id ∘ ⇑m.queryAlphabet)
        (store m.core.tm g.core.tm A (fun _ => []) [])⟩ : (composeMachine m g).Cfg)
    ((A m.queryStack).length + 1) at h
  exact Eq.recOn hcfg h

end

end PlanarHom.OracleReductionComposition
