/-
Adapted from `planar-homomorphisms-lean/PlanarHom/OracleReductionComposition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleReductionCompositionCopy

@[expose] public section

namespace PlanarHom.OracleReductionComposition

noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleSubstitution

variable (m g : OracleTM2) (oracle : Bits → Bits)

theorem clear_protocol (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (q : Bits) :
    Pure m g oracle
      (stage m g.core .clear next v A (pointStack g.core.tm.k₀ (q.map g.core.inputAlphabet.symm)) [])
      (active m.core.tm g.core.tm next v (Function.update A m.answerStack [])
        (g.initial q)) ((A m.answerStack).length+1) := by
  have h := clear_rel (Pure m g oracle) (@pure_trans m g oracle) (.inl m.answerStack)
    (phase .clear next) (callee next g.core.tm.main)
    (fun v r S => pure_step m g oracle (phase .clear next) rfl (v,r) S)
    (v,g.core.tm.initialState) none
    (store m.core.tm g.core.tm A (pointStack g.core.tm.k₀ (q.map g.core.inputAlphabet.symm)) [])
  let S := store m.core.tm g.core.tm A
    (pointStack g.core.tm.k₀ (q.map g.core.inputAlphabet.symm)) []
  let R := Function.update S (.inl m.answerStack) []
  have hs : R = store m.core.tm g.core.tm (Function.update A m.answerStack [])
      (pointStack g.core.tm.k₀ (q.map g.core.inputAlphabet.symm)) [] := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.answerStack
      · subst j; simp [R, S, store, Function.update]
      · simp [R, S, store, Function.update, hj]
    | inr j => cases j <;> simp [R, S, store, Function.update]
  have hcfg :
      (⟨some (callee next g.core.tm.main), ((v, g.core.tm.initialState), none), R⟩ :
        (composeMachine m g).Cfg) =
      active m.core.tm g.core.tm next v (Function.update A m.answerStack [])
        (g.initial q) := by
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · dsimp only [active, OracleTM2.initial]
      rw [initList_stk]
      exact hs
  change Pure m g oracle
    (stage m g.core .clear next v A
      (pointStack g.core.tm.k₀ (q.map g.core.inputAlphabet.symm)) [])
    (⟨some (callee next g.core.tm.main), ((v, g.core.tm.initialState), none), R⟩ :
      (composeMachine m g).Cfg) ((A m.answerStack).length + 1) at h
  exact Eq.recOn hcfg h

end

end PlanarHom.OracleReductionComposition
