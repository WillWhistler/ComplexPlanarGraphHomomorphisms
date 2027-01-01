module

public import SymPlGH.Paper.Section14RecordMoveM2FacesState
public import SymPlGH.Paper.Section14RecordMoveWBRerootAgrees
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The re-rooted tree of a vertex reads its corners from the new root (Lemma 14.8)

The root tree of a vertex of an unmarked state reads the contents of the corners of the vertex after its root, in
order (`UInv.items`). Re-rooted at the black corner of a dart `ra` of the vertex, the tree of the record reads the
corners after `ra`, the old root among them (`rerootAt_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem le_foldr_max_reroot : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max_reroot h).trans (le_max_right _ _)

/-- **The keys of the trees lie below the key bound.** -/
theorem keys_lt_keyBound {r : Record} {t : RTree} (ht : t ∈ r.rtrees) {κ : ℕ} (hκ : κ ∈ t.keys) :
    κ < r.keyBound := by
  have : κ ∈ r.usedKeys := List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩)
  have := le_foldr_max_reroot this
  unfold Record.keyBound
  omega

/-- **The keys of the items of the faces lie below the key bound.** -/
theorem itemKey_lt_keyBound {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {its : List RItem}
    (hits : its ∈ f.2.1) {it : RItem} (hit : it ∈ its) : it.key < r.keyBound := by
  have : it.key ∈ r.usedKeys := List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩))
  have := le_foldr_max_reroot this
  unfold Record.keyBound
  omega

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

/-- **The contour of a root tree split at a black corner** of its vertex: the corners before it, its leaf, the
corners after it; the leaf is not read before. -/
theorem items_split_black {st : OState D} (hu : UInv Kt letters decs PM st) {v : VRec D} (hv : v ∈ st.verts)
    {ra : D} (hra : ra ∈ v.ds) (hb : st.black ra = true) :
    v.tree.items = ((v.ds.take (v.ds.idxOf ra)).map st.cornerItems).flatten ++
        Sum.inr (st.cname ra) :: ((v.ds.drop (v.ds.idxOf ra + 1)).map st.cornerItems).flatten ∧
      (Sum.inr (st.cname ra) : SymPlGH.Decision.Even.Open.Item) ∉ ((v.ds.take (v.ds.idxOf ra)).map st.cornerItems).flatten := by
  have hnd : (v.root :: v.ds).Nodup := (hu.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)).2.1
  have hsplit : v.ds = v.ds.take (v.ds.idxOf ra) ++ ra :: v.ds.drop (v.ds.idxOf ra + 1) := by
    conv_lhs => rw [← List.take_append_drop (v.ds.idxOf ra) v.ds]
    congr 1
    rw [List.drop_eq_getElem_cons (List.idxOf_lt_length_iff.mpr hra), List.getElem_idxOf]
  refine ⟨?_, ?_⟩
  · rw [hu.items v hv]
    conv_lhs => rw [hsplit]
    simp [OState.cornerItems, hb]
  · intro hm
    obtain ⟨its, hits, hm⟩ := List.mem_flatten.mp hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hits
    have hxne : x ≠ ra := by
      intro e
      subst e
      have hn : (v.ds.take (v.ds.idxOf x) ++ x :: v.ds.drop (v.ds.idxOf x + 1)).Nodup := by
        rw [← hsplit]; exact (List.nodup_cons.mp hnd).2
      exact (List.nodup_append.mp hn).2.2 x hx x List.mem_cons_self rfl
    unfold OState.cornerItems at hm
    split_ifs at hm with hbx
    · simp only [List.mem_singleton] at hm
      exact hxne (hu.cname_inj x ra hbx hb (Sum.inr.inj hm.symm))
    · obtain ⟨n, hn⟩ := hu.seg_legs x (by simpa using hbx) _ hm
      cases hn

/-- **The re-rooted tree of a record reads the corners from the new root**: a vertex record `v` of the state whose
tree agrees with the record's tree `tr`, re-rooted at the black corner of its dart `ra`, reads the contents of the
corners of `v` after `ra` (the old root among them). -/
theorem rerootAt_items {r : Record} {nm : Naming} {st : OState D} (hu : UInv Kt letters decs PM st)
    (e : D ≃ Fin r.graph.count) (hcn : ∀ x, st.black x = true → st.cname x = r.graph.cornerNames.getD (e x) 0)
    {v : VRec D} (hv : v ∈ st.verts) {tr : RTree} (hmem : ((e v.root).val, tr) ∈ r.vertexTrees)
    {s : Bool} (hA : CTree.Agrees Kt s v.tree (tr.toCTree r.program nm)) {ra : D} (hra : ra ∈ v.ds)
    (hb : st.black ra = true) (htreeAt : r.treeAt (e ra).val = ((e v.root).val, tr)) :
    ((r.rerootAt r.keyBound (e ra).val).toCTree r.program (rerootNaming nm r.keyBound)).items =
      ((v.reroot st.cname ra).ds.map st.cornerItems).flatten := by
  have hnd : (v.root :: v.ds).Nodup := (hu.records.vertCycle (v.root, v.ds) (List.mem_map_of_mem hv)).2.1
  have hrootb : st.black v.root = true := hu.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
  have hne : (e v.root).val ≠ (e ra).val := by
    intro h
    have := e.injective (Fin.ext h)
    subst this
    exact (List.nodup_cons.mp hnd).1 hra
  obtain ⟨hsplit, hnot⟩ := items_split_black hu hv hra hb
  have hT : (tr.toCTree r.program nm).items = _ := hA.1.symm.trans hsplit
  have hk : st.cname ra ∈ tr.cornerNames := by
    rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, hT]
    exact List.mem_filterMap.mpr ⟨Sum.inr (st.cname ra), by simp, rfl⟩
  have hkeys : ∀ κ ∈ tr.keys, κ < r.keyBound := fun κ hκ =>
    keys_lt_keyBound (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem)) hκ
  have hre : r.rerootAt r.keyBound (e ra).val = tr.rerootIn r.keyBound (st.cname ra) (.corner (st.cname v.root)) := by
    unfold Record.rerootAt
    rw [htreeAt, ite_eq_right_iff.mpr (fun h => absurd h hne), hcn ra hb, hcn v.root hrootb]
  rw [hre, RTree.toCTree_rerootIn r.program nm r.keyBound _ _ _ hkeys hk]
  obtain ⟨P, Q, e₁, e₂⟩ := CTree.items_rerootIn (st.cname ra)
    ((RTree.corner (st.cname v.root)).toCTree r.program (rerootNaming nm r.keyBound)) (tr.toCTree r.program nm)
    (by rw [RTree.leaves_toCTree]; exact hk)
  have hleaves : (tr.toCTree r.program nm).leaves.Nodup := by
    rw [← hA.leaves]
    have := hu.leaves_nodup
    rw [List.flatMap_def] at this
    exact this.sublist (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun v : VRec D => v.tree.leaves) hv))
  have hP := not_mem_prefix_of_nodup e₁ hleaves
  rw [hT] at e₁
  obtain ⟨hPA, hQC⟩ := split_unique e₁ hnot hP
  rw [e₂, ← hPA, ← hQC, VRec.reroot_of_mem st.cname v ra hra]
  simp [RTree.toCTree, CTree.items, OState.cornerItems, hrootb]

end SymPlGH.Paper.Section14Record
