module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvItems

/-!
# The unshaded bigon on records: the items after the visit are keyed (Theorem 14.10, `The diagram`)

Each new item is a side of a new crossing: the two sides of the crossing at the root of a hanging tree on an edge of
`F₁`, the sides of the crossing above a visited root, and the sides of the crossing on the leg of a visited corner,
whose leaf has the corner's name. So every item after the visit is an item of a tree (`visitRecord_itemsOfTrees`) and
the items are keyed (`visitRecord_itemsKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

theorem crossing_mem_visitBase {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) (hh : s.1 ∈ V.host r) {j : ℕ}
    (hj : j < s.2.length) :
    RTree.crossing (V.fringeKey r s.1 j) V.PQ false s.2[j].2 ∈ (V.visitBase r).rtrees := by
  have hs' : V.stretchAfter r s ∈ (V.visitBase r).stretches := by
    simp only [visitBase_stretches]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold stretchAfter at hs'
  rw [if_pos hh] at hs'
  simp only [Record.rtrees, List.mem_append, List.mem_flatMap, List.mem_map]
  refine Or.inr ⟨_, hs', (s.2[j].1, RTree.crossing (V.fringeKey r s.1 j) V.PQ false s.2[j].2), ?_, rfl⟩
  exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩

theorem fringeSides_mem_ritems {e : ℕ} {it : RItem} (h : it ∈ V.fringeSides r e) :
    it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  unfold fringeSides at h
  split at h
  · next he =>
    obtain ⟨j, hj, hit⟩ := List.mem_flatMap.mp h
    have hj' := List.mem_range.mp hj
    unfold stretch at hj'
    cases hl : r.stretches.lookup e with
    | none => rw [hl] at hj'; simp at hj'
    | some l =>
      rw [hl] at hj'
      simp only [Option.getD_some] at hj'
      have hs := stretch_mem_of_lookup _ e l hl
      have hc := crossing_mem_visitBase (V := V) hs he (j := j) hj'
      refine List.mem_flatMap.mpr ⟨_, hc, ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
      simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      rcases hit with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · simp at h

/-- **The key of the leaf of a visited corner that is no root** is the key of its visit. -/
theorem leafKey_name (hs : VisitSpot r V) {x : ℕ} (hx : x < r.graph.count) (hv : V.visited r x = true)
    (hr : isRoot r x = false) : V.leafKey r (r.graph.cornerNames.getD x 0) = some (V.cornerKey x) := by
  cases h : V.leafKey r (r.graph.cornerNames.getD x 0) with
  | none =>
    exfalso
    unfold leafKey at h
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h
    exact h x (List.mem_range.mpr hx) (by simp [hv, hr])
  | some κ =>
    obtain ⟨y, hy, rfl, hvy, hry, hny⟩ := V.leafKey_spec r h
    rw [hs.names_inj y hy x hx hvy hv hry hr hny]

/-- **The two sides of the visit of a visited corner** are items of the trees after the visit. -/
theorem visit_sides_mem (hs : VisitSpot r V) {x : ℕ} (hx : x < r.graph.count) (hv : V.visited r x = true) :
    V.enterItem r x ∈ (V.visitBase r).rtrees.flatMap RTree.ritems ∧
      V.leaveItem r x ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  cases hr : isRoot r x with
  | true =>
    obtain ⟨v, hvm, hv1⟩ := List.any_eq_true.mp hr
    simp only [beq_iff_eq] at hv1
    have hmem : (V.vertexTree r v).2 ∈ (V.visitBase r).rtrees := by
      simp only [Record.rtrees, visitBase_vertexTrees, visitBase_stretches, List.mem_append, List.map_map]
      exact Or.inl (List.mem_map.mpr ⟨v, hvm, rfl⟩)
    rw [vertexTree_snd, if_pos (hv1 ▸ hv)] at hmem
    refine ⟨List.mem_flatMap.mpr ⟨_, hmem, ?_⟩, List.mem_flatMap.mpr ⟨_, hmem, ?_⟩⟩
    · simp [enterItem, hr, RTree.ritems, hv1]
    · simp [leaveItem, hr, RTree.ritems, hv1]
  | false =>
    obtain ⟨t, ht, hn⟩ := List.mem_flatMap.mp (hs.leaf_visited x hx hv hr)
    obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp ht
    have hk := leafKey_name hs hx hv hr
    obtain ⟨h₁, h₂⟩ := RTree.sides_mem_visitLeaves (V.leafKey r) V.PQ (RTree.dropKey V.kQ v.2) _ _
      (by rw [RTree.dropKey_cornerNames]; exact hn) hk
    refine ⟨?_, ?_⟩
    · have : V.enterItem r x = ⟨V.cornerKey x, some true, V.PQ⟩ := by simp [enterItem, hr]
      rw [this]; exact mem_visitBase_ritems_of_vertex hvm h₂
    · have : V.leaveItem r x = ⟨V.cornerKey x, some false, V.PQ⟩ := by simp [leaveItem, hr]
      rw [this]; exact mem_visitBase_ritems_of_vertex hvm h₁

theorem allPrev_lt (hfn : ∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) {u : ℕ} (hu : u ∈ allPrev r) :
    u < r.graph.count := by
  have := (allPrev_perm r).subset hu
  obtain ⟨f, hf, hw⟩ := List.mem_flatMap.mp this
  exact hfn f hf u hw

/-- **Every new item is an item of the trees after the visit.** -/
theorem allNew_mem_ritems (hs : VisitSpot r V) (hfn : ∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count)
    (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) {it : RItem} (h : it ∈ V.allNew r) :
    it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  have hc := hs.code
  rcases List.mem_append.mp ((V.allNew_perm r hlen).subset h) with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
      exact fringeSides_mem_ritems hw
    · obtain ⟨u, hu, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨hv, rfl⟩ := V.mem_sectorX r hw
      exact (visit_sides_mem hs (hc.L_lt _ (hc.R_lt _ (allPrev_lt hfn hu))) hv).1
  · obtain ⟨u, hu, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨hv, rfl⟩ := V.mem_sectorY r hw
    exact (visit_sides_mem hs (hc.Linv_lt_count (hc.R_lt _ (allPrev_lt hfn hu))) hv).2

/-- **The keys of the new items lie at or above `b`.** -/
theorem allNew_key_ge (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) {it : RItem} (h : it ∈ V.allNew r) :
    V.b ≤ it.key := by
  rcases List.mem_append.mp ((V.allNew_perm r hlen).subset h) with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨-, j, -, hk, -⟩ := V.mem_fringeSides r hw
      rw [hk]; unfold fringeKey; omega
    · obtain ⟨u, -, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨-, rfl⟩ := V.mem_sectorX r hw
      simp [enterItem, cornerKey]
  · obtain ⟨u, -, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨-, rfl⟩ := V.mem_sectorY r hw
    simp [leaveItem, cornerKey]

/-- **A kept item is an old item.** -/
theorem allKept_mem (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) {it : RItem} (h : it ∈ V.allKept r) :
    (∃ e, it ∈ r.stretchItems e) ∨ (it ∈ r.allItems ∧ it.key ≠ V.kQ) := by
  unfold allKept at h
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  unfold keptItems at h
  rcases List.mem_append.mp h with h | h
  · exact Or.inl ⟨_, h⟩
  · right
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
    refine ⟨List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨a.2, ?_, List.mem_of_mem_drop h₁⟩⟩, by simpa using h₂⟩
    have hl : f.1.length = (f.1.rotate (f.1.length - 1)).length := by simp
    rw [← map_zip_zip_thd f.1 (f.1.rotate (f.1.length - 1)) f.2.1 hl (hlen f hf).symm]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-! ## The invariants -/

/-- **Every item of a reading after the visit is an item of a tree after the visit.** -/
theorem visitBase_itemsOfTrees (hs : VisitSpot r V) (hfn : ∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count)
    (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length)
    (hT : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    ∀ it ∈ (V.visitBase r).allItems, it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  intro it hit
  rcases List.mem_append.mp ((V.visitBase_allItems_perm r).subset hit) with h | h
  · rcases allKept_mem hlen h with ⟨e, he⟩ | ⟨h₁, h₂⟩
    · exact mem_visitBase_ritems_of_stretchItems he
    · exact mem_visitBase_ritems_of_old (hT it h₁) h₂
  · exact allNew_mem_ritems hs hfn hlen h

/-- **The items after the visit are keyed.** -/
theorem visitBase_itemsKeyed (hs : VisitSpot r V)
    (hfn : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length)
    (hE : r.EntriesStart) (hK : r.ItemsKeyed) (hT : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) :
    (V.visitBase r).ItemsKeyed := by
  have hT' := visitBase_itemsOfTrees hs hfn.2.1 hfn.2.2 hT
  refine ⟨?_, fun it hit => ⟨fun hsome => ?_, fun hnone => ?_⟩⟩
  · show ((V.visitBase r).allItems.map RItem.ks).Nodup
    refine (((V.visitBase_allItems_perm r).map RItem.ks)).nodup_iff.mpr ?_
    rw [List.map_append, List.nodup_append]
    have hsub := (V.allKept_sublist r hE hfn.2.2).map RItem.ks
    refine ⟨hsub.nodup hK.1, allNew_ks_nodup hs hfn, fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    obtain ⟨it', hit', e⟩ := List.mem_map.mp hb
    have h₁ := hs.b_fresh _ (Record.key_mem_of_keyed hK ((V.allKept_sublist r hE hfn.2.2).subset hit))
    have h₂ := allNew_key_ge hfn.2.2 hit'
    have : it'.key = it.key := congrArg Prod.fst e
    omega
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp (hT' it hit)
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKey_of_ritems t it h hsome⟩
  · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp (hT' it hit)
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.readoutKey_of_ritems t it h hnone⟩

end WBVisitKeys

end SymPlGH.Paper.Section14Record
