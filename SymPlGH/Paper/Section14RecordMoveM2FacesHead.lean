module

public import SymPlGH.Paper.Section14RecordMoveM2FacesInterval
public import SymPlGH.Paper.Section14RecordMoveM2FacesReroot
public import SymPlGH.Paper.Section14RecordMoveM2InvReroot
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The contour of the first neighbour from `ra` (Lemma 14.8)

The tree of the first neighbour `x` of the contracted vertex, re-rooted at `ra` (`Record.m2Tx`), reads the corners
of `x` after `ra`, in order (`M2Run.x_items`): the first is the white corner `h` after `ra`, the last the white
corner at `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The dart `ra` read through the enumeration of the run. -/
theorem M2Run.ra_enum (R : M2Run Kt K letters decs PM r nm d st) :
    (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val = r.m2Ra d := by
  unfold Record.m2Ra
  rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]

/-- The corner of `ra` is black. -/
theorem M2Run.ra_black (R : M2Run Kt K letters decs PM r nm d st) :
    st.black (st.S.left⁻¹ (st.S.right R.x₀)) = true := by
  unfold OState.black
  have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
  rw [hli, st.C.colourAcrossEdge]
  have hb := R.black
  unfold OState.black at hb
  rw [st.C.colour_at_next_vertex] at hb
  simpa using hb

/-- **The re-rooted tree of the first neighbour reads its corners from `ra`.** -/
theorem M2Run.x_items (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ v ∈ st.verts, st.S.left⁻¹ (st.S.right R.x₀) ∈ v.root :: v.ds ∧
      CTree.Matches Kt (st.C.shore v.root) v.tree ((r.treeAt (r.m2Ra d)).2.toCTree r.program nm) ∧
      r.treeAt (r.m2Ra d) ∈ r.vertexTrees ∧
      ((r.m2Tx d).toCTree r.program (rerootNaming nm r.keyBound)).items =
        ((v.reroot st.cname (st.S.left⁻¹ (st.S.right R.x₀))).ds.map st.cornerItems).flatten ∧
      IsCycleList st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀) ::
        (v.reroot st.cname (st.S.left⁻¹ (st.S.right R.x₀))).ds) := by
  set ra := st.S.left⁻¹ (st.S.right R.x₀) with hra
  obtain ⟨v, hv, hrav, hmem, hroot, hM⟩ := R.treeAt_spec hu ra
  rw [R.ra_enum] at hmem hroot hM
  have hb := R.ra_black
  have cyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hcyc : IsCycleList st.S.left⁻¹ (ra :: (v.reroot st.cname ra).ds) := by
    obtain ⟨j, hj⟩ := VRec.reroot_list st.cname v ra
    have hr : (v.reroot st.cname ra).root = ra := by
      by_cases h : ra ∈ v.ds
      · rw [VRec.reroot_of_mem st.cname v ra h]
      · rw [VRec.reroot_of_not_mem st.cname v ra h]
        rcases List.mem_cons.mp hrav with h' | h'
        · exact h'.symm
        · exact absurd h' h
    have h2 := cyc.rotate j
    rw [← hj, hr] at h2
    exact h2
  refine ⟨v, hv, hrav, hM, hmem, ?_, hcyc⟩
  have htr : r.treeAt (r.m2Ra d) = ((R.e v.root).val, (r.treeAt (r.m2Ra d)).2) := by
    rw [hroot]
  by_cases hds : ra ∈ v.ds
  · have := rerootAt_items hu R.e R.hN hv (htr ▸ hmem) hM.1 hds hb (by rw [R.ra_enum]; exact htr)
    rw [R.ra_enum] at this
    exact this
  · have hrv : v.root = ra := by
      rcases List.mem_cons.mp hrav with h' | h'
      · exact h'.symm
      · exact absurd h' hds
    have hkeys : ∀ κ ∈ (r.treeAt (r.m2Ra d)).2.keys, κ < r.keyBound := fun κ hκ =>
      keys_lt_keyBound (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)) hκ
    have htx : r.m2Tx d = (r.treeAt (r.m2Ra d)).2 := by
      unfold Record.m2Tx Record.rerootAt
      rw [if_pos (by rw [← hroot, hrv, R.ra_enum])]
    rw [htx, RTree.toCTree_congr r.program nm (rerootNaming nm r.keyBound) _
      (fun κ hκ => rerootNaming_lt nm (hkeys κ hκ)), ← hM.1.1, hu.items v hv,
      VRec.reroot_of_not_mem st.cname v ra hds]

end SymPlGH.Paper.Section14Record
