module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCoreVerts
public import SymPlGH.Paper.Section14RecordMoveM2FacesLegs

/-!
# The unshaded bigon on records: white corners and the items of `κQ` (Theorem 14.10, `The diagram`)

Two distinct white corners of a state with the unmarked invariant read disjoint legs (`seg_disjoint`): each is a
block of the contour of the tree of its vertex. The legs of the items of the trees of a record that describes the
state are distinct (`VisitCtx.visit_items_legs_nodup`), and the only items with the key `κQ` are the two sides of the
crossing `κQ` (`VisitCtx.kQ_item`), whose legs are the two sides of the stack.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## White corners -/

section Seg

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {t : OState D}

/-- A white corner is a further dart of a vertex record. -/
theorem white_mem_ds (hu : UInv Kt letters decs PM t) {u : D} (hw : t.black u = false) :
    ∃ v ∈ t.verts, u ∈ v.ds := by
  have hc := hu.records.vertCover u
  obtain ⟨p, hp, hup⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
  rcases List.mem_cons.mp hup with h | h
  · exfalso
    have hb := hu.records.rootBlack (v.root, v.ds) (List.mem_map_of_mem hv)
    have : t.black u = true := by rw [h]; exact hb
    rw [hw] at this; cases this
  · exact ⟨v, hv, h⟩

/-- The legs of the trees of the vertices are distinct. -/
theorem tree_legs_nodup (hu : UInv Kt letters decs PM t) : (t.verts.flatMap fun v => v.tree.legs).Nodup := by
  have h := (hu.legs_obj.nodup_iff).mpr hu.legs_nodup
  unfold OState.objLegs at h
  exact (List.nodup_append.mp (List.nodup_append.mp h).1).1

/-- A leg of a white corner of a vertex is a leg of its tree, in the block of that corner. -/
theorem seg_leg_mem (hu : UInv Kt letters decs PM t) {v : VRec D} (hv : v ∈ t.verts) {u : D} (huv : u ∈ v.ds)
    (hw : t.black u = false) {n : ℕ} (hn : n ∈ itemLegs (t.seg u)) :
    n ∈ v.tree.legs ∧ n ∈ v.ds.flatMap fun x => itemLegs (t.cornerItems x) := by
  have hb : n ∈ v.ds.flatMap fun x => itemLegs (t.cornerItems x) :=
    List.mem_flatMap.mpr ⟨u, huv, by simpa [OState.cornerItems, hw] using hn⟩
  refine ⟨?_, hb⟩
  rw [CTree.legs_eq_items, hu.items v hv]
  obtain ⟨x, hx, hnx⟩ := List.mem_flatMap.mp hb
  simp only [itemLegs] at hnx
  obtain ⟨it, hit, hget⟩ := List.mem_filterMap.mp hnx
  exact List.mem_filterMap.mpr ⟨it, List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hx, hit⟩, hget⟩

/-- **Two distinct white corners read disjoint legs.** -/
theorem seg_disjoint (hu : UInv Kt letters decs PM t) {u u' : D} (hw : t.black u = false)
    (hw' : t.black u' = false) (hne : u ≠ u') {n : ℕ} (hn : n ∈ itemLegs (t.seg u)) :
    n ∉ itemLegs (t.seg u') := by
  intro hn'
  obtain ⟨v, hv, huv⟩ := white_mem_ds hu hw
  obtain ⟨v', hv', huv'⟩ := white_mem_ds hu hw'
  obtain ⟨h₁, h₂⟩ := seg_leg_mem hu hv huv hw hn
  obtain ⟨h₁', h₂'⟩ := seg_leg_mem hu hv' huv' hw' hn'
  have hvv := eq_of_nodup_flatMap (tree_legs_nodup hu) hv hv' h₁ h₁'
  subst hvv
  have hnd : (v.ds.flatMap fun x => itemLegs (t.cornerItems x)).Nodup := by
    have := (List.nodup_flatMap.mp (tree_legs_nodup hu)).1 v hv
    rw [CTree.legs_eq_items, hu.items v hv] at this
    have e : (v.ds.map t.cornerItems).flatten.filterMap Sum.getLeft? =
        v.ds.flatMap fun x => itemLegs (t.cornerItems x) := by
      simp [List.filterMap_flatten, itemLegs, List.flatMap_def]; rfl
    rwa [e] at this
  exact hne (eq_of_nodup_flatMap hnd huv huv'
    (by simpa [OState.cornerItems, hw] using hn) (by simpa [OState.cornerItems, hw'] using hn'))

end Seg

/-! ## The items of the trees -/

mutual
/-- The key of an item of a tree is a key of the tree. -/
theorem RTree.visit_key_mem : ∀ (t : RTree) {it : RItem}, it ∈ t.ritems → it.key ∈ t.keys
  | .equality cs, _, h => RForest.visit_key_mem cs h
  | .crossing key _ _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    simp only [RTree.keys, List.mem_cons]
    rcases h with rfl | h | rfl
    · exact .inl rfl
    · exact .inr (RTree.visit_key_mem c h)
    · exact .inl rfl
  | .readout key _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, _, h => by simp [RTree.ritems] at h

theorem RForest.visit_key_mem : ∀ (cs : RForest) {it : RItem}, it ∈ cs.ritems → it.key ∈ cs.keys
  | .nil, _, h => by simp [RForest.ritems] at h
  | .cons t rest, _, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact .inl (RTree.visit_key_mem t h)
    · exact .inr (RForest.visit_key_mem rest h)
end

section Items

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The legs of the items of the trees of the record are distinct.** -/
theorem visit_items_legs_nodup : (readingLegs r.program nm (r.rtrees.flatMap RTree.ritems)).Nodup := by
  have hfit : ∀ T ∈ r.rtrees, T.ReadoutsFit r.program := fun T hT => c.si.fit T hT
  have e₁ : readingLegs r.program nm (r.rtrees.flatMap RTree.ritems) =
      r.rtrees.flatMap fun T => (T.toCTree r.program nm).legs := by
    unfold readingLegs
    rw [List.flatMap_assoc]
    exact List.flatMap_congr fun T hT => RTree.readingLegs_ritems_fit r.program nm T (hfit T hT)
  have e₂ : (r.rtrees.flatMap fun T => (T.toCTree r.program nm).legs) = (r.ctrees nm).flatMap CTree.legs := by
    simp [Record.rtrees, Record.ctrees, List.flatMap_append, List.flatMap_map, List.flatMap_assoc,
      Function.comp_def]
  rw [e₁, e₂]
  exact (c.den.2.2.2.2.1.nodup_iff).mp c.hu.legs_nodup

/-- An item of a face of the record is an item of its trees. -/
theorem item_of_face {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {its : List RItem}
    (hits : its ∈ f.2.1) {it : RItem} (hit : it ∈ its) : it ∈ r.rtrees.flatMap RTree.ritems :=
  c.si.itemsOfTrees it (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩)

/-- **The only items with the key `κQ` are the two sides of the crossing `κQ`.** -/
theorem kQ_item {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) (hk : it.key = V.kQ) :
    it = ⟨V.kQ, some false, V.PQ⟩ ∨ it = ⟨V.kQ, some true, V.PQ⟩ := by
  obtain ⟨T, hT, hitT⟩ := List.mem_flatMap.mp hit
  obtain ⟨wQ, hwQ, rest, -, hwQt⟩ := c.treeQ
  have hmemQ : V.kQ ∈ wQ.2.keys := by
    rcases hwQt with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
  have hTQ : T = wQ.2 := eq_of_nodup_flatMap c.si.keysNodup hT
    (List.mem_append_left _ (List.mem_map_of_mem hwQ)) (by rw [← hk]; exact RTree.visit_key_mem T hitT) hmemQ
  subst hTQ
  have hnd := c.keys_nodup_of hwQ
  rcases hwQt with h | ⟨h, -⟩
  · rw [h] at hitT hnd
    simp only [RTree.ritems, RForest.ritems, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, List.nil_append] at hitT
    rcases hitT with (rfl | rfl) | h'
    · exact .inl rfl
    · exact .inr rfl
    · exfalso
      have := RForest.visit_key_mem rest h'
      rw [hk] at this
      simp only [RTree.keys, RForest.keys, List.nil_append, List.cons_append, List.nodup_cons, List.mem_append]
        at hnd
      exact hnd.1 (by simp [this])
  · rw [h] at hitT
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
      List.nil_append] at hitT
    rcases hitT with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

end VisitCtx

end Items

end SymPlGH.Paper.Section14Record
