/-
Adapted from `planar-homomorphisms-lean/PlanarHom/OracleReductionComposition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleReductionCompositionClear

@[expose] public section

namespace PlanarHom.OracleReductionComposition

noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleSubstitution

variable (m g : OracleTM2) (oracle : Bits → Bits)

theorem restore_protocol (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (answer : Bits) :
    Pure m g oracle
      (stage m g.core .restore next v (Function.update A m.answerStack []) (fun _=>[]) answer.reverse)
      (idle m.core.tm g.core.tm ⟨some next,v,
        Function.update A m.answerStack (answer.map m.answerAlphabet.symm)⟩) (answer.length+1) := by
  have h := transfer_rel (Pure m g oracle) (@pure_trans m g oracle)
    temp (.inl m.answerStack) (by intro h; cases h) id m.answerAlphabet.symm
    (phase .restore next) (caller next)
    (fun v r S => pure_step m g oracle (phase .restore next) rfl (v,r) S)
    (v,g.core.tm.initialState) none
    (store m.core.tm g.core.tm (Function.update A m.answerStack []) (fun _=>[]) answer.reverse)
  let S := store m.core.tm g.core.tm (Function.update A m.answerStack [])
    (fun _ => []) answer.reverse
  let R := transferStore temp (.inl m.answerStack)
    (⇑m.answerAlphabet.symm ∘ id) S
  have hs : R = store m.core.tm g.core.tm
      (Function.update A m.answerStack (answer.map m.answerAlphabet.symm))
      (fun _ => []) [] := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.answerStack
      · subst j
        simp [R, S, transferStore, store, Function.update, temp,
          List.map_reverse]
        exact List.append_nil _
      · simp [R, S, transferStore, store, Function.update, temp, hj]
    | inr j =>
      cases j with
      | inl j => simp [R, S, transferStore, store, Function.update, temp]
      | inr u => cases u; simp [R, S, transferStore, store, Function.update, temp]
  have hcfg :
      (⟨some (caller next), ((v, g.core.tm.initialState), none), R⟩ :
        (composeMachine m g).Cfg) =
      idle m.core.tm g.core.tm
        ⟨some next, v, Function.update A m.answerStack
          (answer.map m.answerAlphabet.symm)⟩ := by
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · exact hs
  change Pure m g oracle
    (stage m g.core .restore next v (Function.update A m.answerStack [])
      (fun _ => []) answer.reverse)
    (⟨some (caller next), ((v, g.core.tm.initialState), none), R⟩ :
      (composeMachine m g).Cfg) ((S temp).length + 1) at h
  have hh : Pure m g oracle
      (stage m g.core .restore next v (Function.update A m.answerStack [])
        (fun _ => []) answer.reverse)
      (idle m.core.tm g.core.tm
        ⟨some next, v, Function.update A m.answerStack
          (answer.map m.answerAlphabet.symm)⟩) ((S temp).length + 1) :=
    Eq.recOn hcfg h
  have hn : (S temp).length + 1 = answer.length + 1 := by simp [S]
  exact Eq.recOn hn hh

end

end PlanarHom.OracleReductionComposition
