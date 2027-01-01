/-
Adapted from `planar-homomorphisms-lean/PlanarHom/OracleReductionComposition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleReductionCompositionRestore

@[expose] public section

namespace PlanarHom.OracleReductionComposition

noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleSubstitution

variable (m g : OracleTM2) (oracle : Bits → Bits)

theorem drain_protocol (next : m.core.tm.Λ) (v : m.core.tm.σ)
    (A : ∀ k,List (m.core.tm.Γ k)) (answer : Bits) :
    Pure m g oracle (active m.core.tm g.core.tm next v A (g.final answer))
      (stage m g.core .restore next v A (fun _=>[]) answer.reverse) (answer.length+1) := by
  have h := transfer_rel (Pure m g oracle) (@pure_trans m g oracle)
    (.inr (.inl g.core.tm.k₁)) temp (by intro h; cases h)
    g.core.outputAlphabet id (phase .drain next) (phase .restore next)
    (fun v r S => pure_step m g oracle (phase .drain next) rfl (v,r) S)
    (v,g.core.tm.initialState) none
    (store m.core.tm g.core.tm A (pointStack g.core.tm.k₁ (answer.map g.core.outputAlphabet.symm)) [])
  let S := store m.core.tm g.core.tm A
    (pointStack g.core.tm.k₁ (answer.map g.core.outputAlphabet.symm)) []
  let R := transferStore (.inr (.inl g.core.tm.k₁)) temp
    (id ∘ ⇑g.core.outputAlphabet) S
  have hs : R = store m.core.tm g.core.tm A (fun _ => []) answer.reverse := by
    funext j
    cases j with
    | inl j => simp [R, S, transferStore, store, Function.update, temp]
    | inr j =>
      cases j with
      | inl j =>
        by_cases hj : j = g.core.tm.k₁
        · subst j; simp [R, S, transferStore, store, pointStack, Function.update, temp]
        · simp [R, S, transferStore, store, pointStack, Function.update, temp, hj]
      | inr u =>
        cases u
        simp [R, S, transferStore, store, pointStack, Function.update,
          temp, List.map_map, Function.comp_def]
        exact List.append_nil _
  have hstart :
      (stage m g.core .drain next v A
        (pointStack g.core.tm.k₁ (answer.map g.core.outputAlphabet.symm)) []) =
      active m.core.tm g.core.tm next v A (g.final answer) := by
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · dsimp only [active, OracleTM2.final]
      rw [haltList_stk]
      rfl
  have hend :
      (⟨some (phase .restore next), ((v, g.core.tm.initialState), none), R⟩ :
        (composeMachine m g).Cfg) =
      stage m g.core .restore next v A (fun _ => []) answer.reverse := by
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · exact hs
  change Pure m g oracle
    (stage m g.core .drain next v A
      (pointStack g.core.tm.k₁ (answer.map g.core.outputAlphabet.symm)) [])
    (⟨some (phase .restore next), ((v, g.core.tm.initialState), none), R⟩ :
      (composeMachine m g).Cfg) ((S (.inr (.inl g.core.tm.k₁))).length + 1) at h
  have h' : Pure m g oracle (active m.core.tm g.core.tm next v A (g.final answer))
      (⟨some (phase .restore next), ((v, g.core.tm.initialState), none), R⟩ :
        (composeMachine m g).Cfg) ((S (.inr (.inl g.core.tm.k₁))).length + 1) :=
    Eq.recOn hstart h
  have h'' : Pure m g oracle (active m.core.tm g.core.tm next v A (g.final answer))
      (stage m g.core .restore next v A (fun _ => []) answer.reverse)
      ((S (.inr (.inl g.core.tm.k₁))).length + 1) := Eq.recOn hend h'
  have hn : (S (.inr (.inl g.core.tm.k₁))).length + 1 = answer.length + 1 := by
    simp [S, pointStack]
  exact Eq.recOn hn h''

end

end PlanarHom.OracleReductionComposition
