module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextState
public import SymPlGH.Paper.Section14RecordMoveM2FacesDart

/-!
# The old entries of the state against the old entries of the record (Lemma 14.8)

An entry of a face of the record reads, after the items of its stretch, the legs of the white corner where the walk
of the state turned (`M2Run.drop_legs`); the old legs of the moved interval are the fringe legs of `b`, the legs of the
white corner of `z` and the fringe legs of `c` (`M2Run.oldLegs_eq`).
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

/-- **After the items of its stretch an entry reads the legs of the white corner where the walk turned.** -/
theorem M2Run.drop_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : Dt}
    (hw : (R.e w).val ∈ f.1) :
    readingLegs r.program nm ((faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length) =
      itemLegs (st.seg (st.S.left⁻¹ w)) := by
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hN).1 f hf
  have e₁ := R.old_entry hu hI hf hw
  have l₁ := congrArg itemLegs e₁
  rw [itemLegs_map_inl, itemLegs_entry] at l₁
  have hpre := entry_starts hI.entriesStart hf hw hnd (hlen f hf)
  have hsplit : faceItems f (R.e w).val = r.stretchItems (r.graph.R (R.e w).val) ++
      (faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.drop_left]
  have h2 : readingLegs r.program nm (faceItems f (R.e w).val) =
      readingLegs r.program nm (r.stretchItems (r.graph.R (R.e w).val)) ++ readingLegs r.program nm
        ((faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length) := by
    conv_lhs => rw [hsplit]
    exact readingLegs_app_fuse _ _ _ _
  rw [h2, R.stretch_legs hI w] at l₁
  rw [← right_inv_facePerm]
  exact (List.append_cancel_left l₁).symm

/-- **The old legs of the moved interval**: the fringe legs of `b`, the legs of the white corner of `z`, the fringe
legs of `c`. -/
theorem M2Run.oldLegs_eq (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    r.m2OldLegs nm d = st.deco.fringeLegs (st.S.right R.x₀) ++ itemLegs (st.seg (st.S.left R.x₀)) ++
      st.deco.fringeLegs (st.S.left R.x₀) := by
  obtain ⟨v, hv, hxv, hmem, hroot, hM⟩ := R.treeAt_spec hu R.x₀
  rw [R.hx] at hmem hM
  obtain ⟨hr, hds⟩ := R.z_record hu hv hxv
  have hzr : (r.treeAt (r.m2z d)).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)
  rw [m2OldLegs_eq_intervalLegs (K := K) R.e R.hR R.hL R.hFr hI.fit d R.hx v.tree hM.1.legs (hI.fit _ hzr)]
  -- the tree of `z` reads its one white corner
  have hwl : st.black (st.S.left R.x₀) = false := by rw [black_left, R.black]; rfl
  have hLv : st.S.left R.x₀ ∈ v.ds := by
    have hs : st.S.left.SameCycle v.root (st.S.left R.x₀) := by rw [hr]; exact ⟨1, by simp⟩
    rcases List.mem_cons.mp ((vertex_sameCycle_iff hu hv _).mp hs) with e | e
    · rw [e, hr, R.black] at hwl; exact absurd hwl (by decide)
    · exact e
  have hdsv : v.ds = [st.S.left R.x₀] := by
    have hnd : (v.root :: v.ds).Nodup := (hu.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)).2.1
    have hnd' := (List.nodup_cons.mp hnd).2
    rcases hl : v.ds with _ | ⟨a, l⟩
    · rw [hl] at hLv; exact absurd hLv List.not_mem_nil
    · have ha := hds a (by rw [hl]; exact List.mem_cons_self)
      cases l with
      | nil => rw [ha]
      | cons b l =>
        have hb := hds b (by rw [hl]; simp)
        rw [hl, ha, hb] at hnd'
        simp at hnd'
  have hlegs : v.tree.legs = itemLegs (st.seg (st.S.left R.x₀)) := by
    rw [CTree.legs_eq_items, hu.items v hv, hdsv]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, OState.cornerItems,
      hwl]
    rfl
  simp only [intervalLegs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hlegs]
  rfl

/-- The legs of an old entry of the record: the fringe legs of its edge and the legs of the white corner where the
walk turned. -/
theorem M2Run.entry_legs (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : Dt}
    (hw : (R.e w).val ∈ f.1) :
    readingLegs r.program nm (faceItems f (R.e w).val) =
      st.deco.fringeLegs (st.S.right w) ++ itemLegs (st.seg (st.S.left⁻¹ w)) := by
  have l₁ := congrArg itemLegs (R.old_entry hu hI hf hw)
  rw [itemLegs_map_inl, itemLegs_entry] at l₁
  rw [← l₁]
  show _ = st.deco.fringeLegs (st.S.right w) ++ itemLegs (st.seg (st.S.left⁻¹ w))
  rw [← right_inv_facePerm]
  rfl

/-- The old items of the stretch of a dart read the fringe legs of its edge. -/
theorem M2Run.take_legs (hI : RunInvCore K r) (R : M2Run Kt K letters decs PM r nm d st)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : Dt} (hw : (R.e w).val ∈ f.1) :
    readingLegs r.program nm ((faceItems f (R.e w).val).take (r.stretchItems (r.graph.R (R.e w).val)).length) =
      st.deco.fringeLegs (st.S.right w) := by
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hpre := entry_starts hI.entriesStart hf hw ((List.nodup_flatMap.mp hN).1 f hf) (hlen f hf)
  rw [← List.prefix_iff_eq_take.mp hpre]
  exact R.stretch_legs hI w

end SymPlGH.Paper.Section14Record
