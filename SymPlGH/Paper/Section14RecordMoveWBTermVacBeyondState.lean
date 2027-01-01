module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCtxState

/-!
# The unshaded bigon on records: the dart before `kb` in its face (Theorem 14.10)

The darts of a face of a record describing a state form a cycle of the face walk, so the dart after a dart `x` in the
list of the face is `φ x` (`vac_nextIn_cycle`) and the dart before `x` lies in the same face (`vac_inv_mem_cycle`).
So the face of `kb` holds the dart `φ⁻¹ kb` beyond the stem, and `kb` follows it (`vac_beyond_faces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- The dart before a dart of a cycle list lies in the list. -/
theorem vac_inv_mem_cycle {Dt : Type} {φ : Equiv.Perm Dt} {L : List Dt} (hcyc : IsCycleList φ L) {x : Dt}
    (hx : x ∈ L) : φ⁻¹ x ∈ L := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rw [IsCycleList.inv_getElem hcyc k hk]
  exact List.mem_rotate.mp (List.getElem_mem _)

/-- **The dart after a dart in the list of a face is its image under the face walk.** -/
theorem vac_nextIn_cycle {Dt : Type} {m : ℕ} {e : Dt ≃ Fin m} {φ : Equiv.Perm Dt} {L : List ℕ}
    (hlt : ∀ j ∈ L, j < m) (hnd : L.Nodup) (hcyc : IsCycleList φ (dartsOf e L)) {x : Dt} (hx : (e x).val ∈ L) :
    nextIn L (e x).val = (e (φ x)).val := by
  have hL := vac_dartsOf_length e L hlt
  obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
  have hk' : k < (dartsOf e L).length := by omega
  have hxk : (dartsOf e L)[k] = x := by
    apply e.injective; apply Fin.ext; rw [vac_dartsOf_getElem e L hlt k hk', hkx]
  have hstep := hcyc.2.2 k hk'
  rw [hxk] at hstep
  have hpos : 0 < L.length := by omega
  have hm : (k + 1) % L.length < L.length := Nat.mod_lt _ hpos
  unfold nextIn
  rw [← hkx, hnd.idxOf_getElem k hk, List.getD_eq_getElem _ _ hm, hstep,
    vac_dartsOf_getElem e L hlt _ (by rw [hL] at *; exact Nat.mod_lt _ (by omega))]
  simp [hL]

section Beyond

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}

/-- **The face of `kb` holds the dart before it, and `kb` follows it there.** -/
theorem vac_beyond_faces (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) (hs : StageInv K letters r)
    {kb : Dt} {b : ℕ} (hb : b = (e ((facePerm t.S)⁻¹ kb)).val) :
    (∀ f ∈ r.faces, b ∈ f.1 → (e kb).val ∈ f.1 ∧ nextIn f.1 b = (e kb).val) ∧
      ∀ f ∈ r.faces, (e kb).val ∈ f.1 → b ∈ f.1 := by
  subst hb
  have key : ∀ f ∈ r.faces, IsCycleList (facePerm t.S) (dartsOf e f.1) := fun f hf => by
    obtain ⟨-, -, -, -, hcyc, -⟩ := vac_faces_state hu hD f hf
    exact hcyc
  refine ⟨fun f hf hbf => ?_, fun f hf hkf => ?_⟩
  · have hn := vac_nextIn_cycle (hs.facesNodup.2.1 f hf) ((List.nodup_flatMap.mp hs.facesNodup.1).1 f hf)
      (key f hf) hbf
    rw [show facePerm t.S ((facePerm t.S)⁻¹ kb) = kb by simp] at hn
    refine ⟨?_, hn⟩
    have hmem : (facePerm t.S) ((facePerm t.S)⁻¹ kb) ∈ dartsOf e f.1 := by
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem ((vac_mem_dartsOf e).mpr hbf)
      have := (key f hf).2.2 k hk
      rw [hkx] at this
      rw [this]; exact List.getElem_mem _
    rw [show facePerm t.S ((facePerm t.S)⁻¹ kb) = kb by simp] at hmem
    exact (vac_mem_dartsOf e).mp hmem
  · exact (vac_mem_dartsOf e).mp (vac_inv_mem_cycle (key f hf) ((vac_mem_dartsOf e).mpr hkf))

end Beyond

end SymPlGH.Paper.Section14Record
