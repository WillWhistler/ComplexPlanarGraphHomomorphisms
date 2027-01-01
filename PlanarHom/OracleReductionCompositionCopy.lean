/-
Adapted from `planar-homomorphisms-lean/PlanarHom/OracleReductionComposition.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.OracleReductionCompositionSave

@[expose] public section

namespace PlanarHom.OracleReductionComposition

noncomputable section
open Turing Turing.TM2 PlanarHom.Complexity PlanarHom.MachineComposition
open PlanarHom.OracleSubstitution

variable (m g : OracleTM2) (oracle : Bits → Bits)

theorem copy_protocol (next : m.core.tm.Λ) (v : m.core.tm.σ) (A : ∀ k,List (m.core.tm.Γ k)) :
    Pure m g oracle
      (stage m g.core .copy next v (Function.update A m.queryStack []) (fun _=>[])
        ((A m.queryStack).map m.queryAlphabet).reverse)
      (stage m g.core .clear next v A
        (pointStack g.core.tm.k₀ (((A m.queryStack).map m.queryAlphabet).map g.core.inputAlphabet.symm)) [])
      ((A m.queryStack).length+1) := by
  have h := transfer₂_rel (Pure m g oracle) (@pure_trans m g oracle)
    temp (.inl m.queryStack) (.inr (.inl g.core.tm.k₀))
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id m.queryAlphabet.symm g.core.inputAlphabet.symm (phase .copy next) (phase .clear next)
    (fun v r S => pure_step m g oracle (phase .copy next) rfl (v,r) S)
    (v,g.core.tm.initialState) none
    (store m.core.tm g.core.tm (Function.update A m.queryStack []) (fun _=>[])
      ((A m.queryStack).map m.queryAlphabet).reverse)
  let S := store m.core.tm g.core.tm (Function.update A m.queryStack []) (fun _ => [])
    ((A m.queryStack).map m.queryAlphabet).reverse
  let R := transfer₂Store temp (.inl m.queryStack) (.inr (.inl g.core.tm.k₀))
    (⇑m.queryAlphabet.symm ∘ id) (⇑g.core.inputAlphabet.symm ∘ id) S
  have hs : R = store m.core.tm g.core.tm A
      (pointStack g.core.tm.k₀
        (((A m.queryStack).map m.queryAlphabet).map g.core.inputAlphabet.symm)) [] := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = m.queryStack
      · subst j
        simp [R, S, transfer₂Store, transferStore, store, Function.update,
          temp, List.map_reverse, List.map_map, Function.comp_def]
        exact List.append_nil _
      · simp [R, S, transfer₂Store, transferStore, store, Function.update,
          temp, hj, List.map_reverse, List.map_map, Function.comp_def]
    | inr j =>
      cases j with
      | inl j =>
        by_cases hj : j = g.core.tm.k₀
        · subst j
          simp [R, S, transfer₂Store, transferStore, store, pointStack,
            Function.update, temp, List.map_reverse, List.map_map, Function.comp_def]
          exact List.append_nil _
        · simp [R, S, transfer₂Store, transferStore, store, pointStack,
            Function.update, temp, hj, List.map_reverse, List.map_map, Function.comp_def]
      | inr u => cases u; simp [R, S, transfer₂Store, transferStore, store,
          Function.update, temp]
  have hcfg :
      (⟨some (phase .clear next), ((v, g.core.tm.initialState), none), R⟩ :
        (composeMachine m g).Cfg) =
      stage m g.core .clear next v A
        (pointStack g.core.tm.k₀
          (((A m.queryStack).map m.queryAlphabet).map g.core.inputAlphabet.symm)) [] := by
    apply OracleSubstitution.cfg_ext
    · rfl
    · rfl
    · exact hs
  change Pure m g oracle
    (stage m g.core .copy next v (Function.update A m.queryStack []) (fun _ => [])
      ((A m.queryStack).map m.queryAlphabet).reverse)
    (⟨some (phase .clear next), ((v, g.core.tm.initialState), none), R⟩ :
      (composeMachine m g).Cfg) ((S temp).length + 1) at h
  have hh : Pure m g oracle
      (stage m g.core .copy next v (Function.update A m.queryStack []) (fun _ => [])
        ((A m.queryStack).map m.queryAlphabet).reverse)
      (stage m g.core .clear next v A
        (pointStack g.core.tm.k₀
          (((A m.queryStack).map m.queryAlphabet).map g.core.inputAlphabet.symm)) [])
      ((S temp).length + 1) := Eq.recOn hcfg h
  have hn : (S temp).length + 1 = (A m.queryStack).length + 1 := by
    simp [S]
  exact Eq.recOn hn hh

end

end PlanarHom.OracleReductionComposition
