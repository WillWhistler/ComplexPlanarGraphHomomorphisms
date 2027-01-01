module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacClean
public import SymPlGH.Paper.Section14RecordMoveWBClearRootSafe
public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# The cleaned cleared state of a white bigon (proof of Theorem 14.10, `Clearing`)

The cleared state of a white bigon of the lift of a clean unmarked state, stripped and cleaned by the repeated
deletion of ghosts (`OState.clean₃`), is similar to its canonical cleaned state: every root tree is safe, so the
deletion is the deletion of all ghosts at once (`clean₃_eq_dropGhosts`), which is similar to the canonical cleaned
state (`clean_similar_canon`). So a record describing the canonical cleaned state describes the cleaned one
(`denotesE_clean_wbClear`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A record describing the canonical cleaned cleared state describes the cleaned cleared state.** -/
theorem denotesE_clean_wbClear (laws : KitLaws Kt letters decs) {st : OState Dt} {ds : List Dt} {c d : Dt}
    (hu : UInv Kt letters decs PM st) (hcl : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hoi : OpenInv Kt letters decs PM (st.liftAt c)) (h : WBAt (st.liftAt c) d)
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (((st.liftAt c).wbClear Kt d).canon Kt)) :
    DenotesE Kt K r nm e (((st.liftAt c).wbClear Kt d).strip.clean₃ Kt) := by
  obtain ⟨hc, -⟩ := h.wbClear_spec laws hoi
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  have huc : UInv Kt letters decs PM ((st.liftAt c).wbClear Kt d).strip := OState.uinv_strip hc.inv hc.supply hpc
  have hrs : ∀ v ∈ ((st.liftAt c).wbClear Kt d).strip.verts, v.tree.RootSafe := by
    intro v hv
    obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
    exact h.wbClear_rootSafe laws hoi (liftAt_rootSafe hu hcl spot) u hu'
  have hsim : (((st.liftAt c).wbClear Kt d).strip.clean₃ Kt).Similar Kt.dim
      (((st.liftAt c).wbClear Kt d).canon Kt) := by
    rw [clean₃_eq_dropGhosts Kt hrs]
    exact clean_similar_canon huc hpc
  exact hD.of_similar hsim.symm

end SymPlGH.Paper.Section14Record
