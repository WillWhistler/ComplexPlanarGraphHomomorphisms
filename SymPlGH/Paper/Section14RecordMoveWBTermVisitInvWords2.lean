module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvWords

/-!
# The unshaded bigon on records: the strings of the sides of the visits (Theorem 14.10, `The diagram`)

The leaving side of every visit reads the string `PQ` and its entering side `PQ^∨` (`itemWord_leaveOf`,
`itemWord_enterOf`); the old items with keys below `b` read what they read before the visit (`itemWord_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

section Visits

variable (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup)
  (hsk : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count)
include hs hk hsk

theorem itemWord_leaveItem {x : ℕ} (hx : x < r.graph.count) (hvis : V.visited r x = true) :
    (V.visitBase r).itemWord (V.leaveItem r x) = r.program.word V.PQ := by
  cases hr : isRoot r x with
  | true =>
    obtain ⟨v, hv, hv1⟩ := List.any_eq_true.mp hr
    simp only [beq_iff_eq] at hv1
    have hi := visitBase_inv_root hs hk hsk hv (hv1 ▸ hvis)
    rw [hv1] at hi
    rw [Record.itemWord_of_inv _ _ hi]
    simp [leaveItem, hr, crossWord]
  | false =>
    have hi := visitBase_inv_leaf hs hk hsk hx hvis hr
    rw [Record.itemWord_of_inv _ _ hi]
    simp [leaveItem, hr, crossWord, dualWord_dualWord]

theorem itemWord_enterItem {x : ℕ} (hx : x < r.graph.count) (hvis : V.visited r x = true) :
    (V.visitBase r).itemWord (V.enterItem r x) = WordNode.dualWord (r.program.word V.PQ) := by
  cases hr : isRoot r x with
  | true =>
    obtain ⟨v, hv, hv1⟩ := List.any_eq_true.mp hr
    simp only [beq_iff_eq] at hv1
    have hi := visitBase_inv_root hs hk hsk hv (hv1 ▸ hvis)
    rw [hv1] at hi
    rw [Record.itemWord_of_inv _ _ hi]
    simp [enterItem, hr, crossWord]
  | false =>
    have hi := visitBase_inv_leaf hs hk hsk hx hvis hr
    rw [Record.itemWord_of_inv _ _ hi]
    simp [enterItem, hr, crossWord]

/-- The visits in host order exist: their corners are visited darts and their hanging trees lie on their edges. -/
theorem visitTagged_spec {a : ℕ × Visit} (ha : a ∈ V.visitTagged r) :
    a.1 ∈ V.host r ∧ ((∃ x, a.2 = .corner x ∧ x < r.graph.count ∧ V.visited r x = true) ∨
      ∃ j, a.2 = .fringe a.1 j ∧ j < (stretch r a.1).length) := by
  unfold visitTagged at ha
  obtain ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
  refine ⟨he, ?_⟩
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
    exact Or.inr ⟨j, rfl, List.mem_range.mp hj⟩
  · split at hz
    · next hvis =>
      simp only [List.mem_singleton] at hz
      subst hz
      exact Or.inl ⟨_, rfl, hs.code.R_lt e (hs.host_lt e he), hvis⟩
    · simp at hz

theorem itemWord_leaveOf {a : ℕ × Visit} (ha : a ∈ V.visitTagged r) :
    (V.visitBase r).itemWord (V.leaveOf r a.2) = r.program.word V.PQ := by
  obtain ⟨he, (⟨x, hx, hxc, hvis⟩ | ⟨j, hj, hjl⟩)⟩ := visitTagged_spec hs hk hsk ha
  · rw [hx]; exact itemWord_leaveItem hs hk hsk hxc hvis
  · rw [hj]
    have hi := visitBase_inv_fringe hs hk hsk he hjl
    show (V.visitBase r).itemWord ⟨V.fringeKey r a.1 j, some true, V.PQ⟩ = _
    rw [Record.itemWord_of_inv _ _ hi]
    simp [crossWord]

theorem itemWord_enterOf {a : ℕ × Visit} (ha : a ∈ V.visitTagged r) :
    (V.visitBase r).itemWord (V.enterOf r a.2) = WordNode.dualWord (r.program.word V.PQ) := by
  obtain ⟨he, (⟨x, hx, hxc, hvis⟩ | ⟨j, hj, hjl⟩)⟩ := visitTagged_spec hs hk hsk ha
  · rw [hx]; exact itemWord_enterItem hs hk hsk hxc hvis
  · rw [hj]
    have hi := visitBase_inv_fringe hs hk hsk he hjl
    show (V.visitBase r).itemWord ⟨V.fringeKey r a.1 j, some false, V.PQ⟩ = _
    rw [Record.itemWord_of_inv _ _ hi]
    simp [crossWord]

end Visits

/-! ## The old items -/

theorem leafKey_ge {c κ : ℕ} (h : V.leafKey r c = some κ) : V.b ≤ κ := by
  obtain ⟨x, -, rfl, -⟩ := V.leafKey_spec r h
  unfold cornerKey; omega

theorem invOf_vertexTree_old {k : ℕ} (hk : k < V.b) (v : ℕ × RTree) :
    RTree.invOf k (V.vertexTree r v).2 = RTree.invOf k (RTree.visitLeaves (V.leafKey r) V.PQ
      (RTree.dropKey V.kQ v.2)) := by
  rw [vertexTree_snd]
  split
  · have hne : V.cornerKey v.1 ≠ k := by unfold cornerKey; omega
    simp only [RTree.invOf, if_neg hne]; rfl
  · rfl

theorem invOf_inner_old {k : ℕ} (hk : k < V.b) (t : RTree) :
    RTree.invOf k (RTree.visitLeaves (V.leafKey r) V.PQ (RTree.dropKey V.kQ t)) =
      RTree.invOf k (RTree.dropKey V.kQ t) := by
  refine RTree.invOf_visitLeaves _ _ _ _ fun hm => ?_
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hm
  have := leafKey_ge hc; omega

theorem stretch_invOf_old {k : ℕ} (hk : k < V.b) (s : ℕ × List (Bool × RTree)) :
    ((V.stretchAfter r s).2.map Prod.snd).map (RTree.invOf k) = (s.2.map Prod.snd).map (RTree.invOf k) := by
  unfold stretchAfter
  split
  · apply List.ext_getElem (by simp)
    intro j h₁ h₂
    have hne : V.fringeKey r s.1 j ≠ k := by unfold fringeKey; omega
    simp [List.getElem_mapIdx, RTree.invOf, hne]
  · rfl

theorem visitBase_rtrees_map {k : ℕ} :
    (V.visitBase r).rtrees.map (RTree.invOf k) =
      (r.vertexTrees.map fun v => RTree.invOf k (V.vertexTree r v).2) ++
        r.stretches.flatMap fun s => ((V.stretchAfter r s).2.map Prod.snd).map (RTree.invOf k) := by
  simp only [Record.rtrees, visitBase_vertexTrees, visitBase_stretches, List.map_append, List.map_map,
    List.map_flatMap, List.flatMap_map]
  rfl

theorem r_rtrees_map {k : ℕ} :
    r.rtrees.map (RTree.invOf k) = (r.vertexTrees.map fun v => RTree.invOf k v.2) ++
      r.stretches.flatMap fun s => (s.2.map Prod.snd).map (RTree.invOf k) := by
  simp only [Record.rtrees, List.map_append, List.map_map, List.map_flatMap]
  rfl

/-- **An old item other than a side of `κQ` reads what it read.** -/
theorem headD_old {k : ℕ} (hk : k < V.b) (hkQ : k ≠ V.kQ) :
    ((V.visitBase r).rtrees.map (RTree.invOf k)).reduceOption.headD false =
      (r.rtrees.map (RTree.invOf k)).reduceOption.headD false := by
  rw [visitBase_rtrees_map, r_rtrees_map]
  congr 3
  · refine List.map_congr_left fun v _ => ?_
    rw [invOf_vertexTree_old hk, invOf_inner_old hk, RTree.invOf_dropKey _ _ _ hkQ]
  · congr 1; funext s'; exact stretch_invOf_old hk s'

theorem headD_append_none {l m : List (Option Bool)} (h : ∀ x ∈ l, x = none) :
    (l ++ m).reduceOption.headD false = m.reduceOption.headD false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [h a List.mem_cons_self, List.cons_append, List.reduceOption_cons_of_none]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **The sides of `κQ` read the passage after the visit too.** -/
theorem headD_kQ (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup) (hkb : V.kQ < V.b) :
    ((V.visitBase r).rtrees.map (RTree.invOf V.kQ)).reduceOption.headD false = false := by
  have hv : ∀ v ∈ r.vertexTrees, RTree.invOf V.kQ (V.vertexTree r v).2 = none := by
    intro v _
    rw [invOf_vertexTree_old hkb, invOf_inner_old hkb]
    refine RTree.invOf_of_not_mem _ _ ?_
    rw [RTree.dropKey_crossingKeys]
    simp
  rw [visitBase_rtrees_map, headD_append_none (by
    intro x hx; obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hx; exact hv v hv')]
  have hS : (r.stretches.flatMap fun s => ((V.stretchAfter r s).2.map Prod.snd).map (RTree.invOf V.kQ)) =
      r.stretches.flatMap fun s => (s.2.map Prod.snd).map (RTree.invOf V.kQ) := by
    congr 1; funext s'; exact stretch_invOf_old hkb s'
  rw [hS]
  have h₀ := hs.kQ_inv
  rw [r_rtrees_map] at h₀
  by_cases hex : ∃ v ∈ r.vertexTrees, RTree.invOf V.kQ v.2 ≠ none
  · obtain ⟨v, hvm, hne⟩ := hex
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
    rw [← List.map_flatMap]
    refine headD_invOf_absent fun t ht => ?_
    by_contra hne'
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne'
    have h₁ := RTree.crossingKey_mem_keys _ _ (RTree.mem_crossingKeys_of_invOf hi)
    have h₂ := RTree.crossingKey_mem_keys _ _ (RTree.mem_crossingKeys_of_invOf hj)
    unfold Record.rtrees at hk
    rw [List.flatMap_append, List.nodup_append] at hk
    exact hk.2.2 _ (List.mem_flatMap.mpr ⟨v.2, List.mem_map.mpr ⟨v, hvm, rfl⟩, h₁⟩) _
      (List.mem_flatMap.mpr ⟨t, ht, h₂⟩) rfl
  · push_neg at hex
    rw [headD_append_none (by intro x hx; obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hx; exact hex v hv')] at h₀
    exact h₀

theorem itemWord_old (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup) {it : RItem}
    (hit : it.key < V.b) : (V.visitBase r).itemWord it = r.itemWord it := by
  by_cases hkQ : it.key = V.kQ
  · have h₁ := headD_kQ hs hk (hkQ ▸ hit)
    rw [← hkQ] at h₁
    have h₂ := hs.kQ_inv
    rw [← hkQ] at h₂
    rw [Record.itemWord_of_inv _ _ h₁, Record.itemWord_of_inv _ _ h₂]; rfl
  · rw [Record.itemWord_of_inv _ _ (headD_old hit hkQ), Record.itemWord_of_inv _ _ rfl]; rfl

end WBVisitKeys

end SymPlGH.Paper.Section14Record
