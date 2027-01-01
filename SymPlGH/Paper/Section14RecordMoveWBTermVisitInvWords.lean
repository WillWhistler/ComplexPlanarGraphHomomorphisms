module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFold

/-!
# The unshaded bigon on records: the strings of the items after the visit (Theorem 14.10, `The diagram`)

The orientation of the crossing with a key, read from the trees (`Record.itemWord`), is that of the only crossing with
that key when the keys are distinct (`headD_invOf_unique`). After the visit the old crossings other than `κQ` keep their
orientations; the crossings of the visits of the corners that are no roots take the inverse passage, those above the
roots and at the roots of the hanging trees the passage (`visitBase_inv_cornerKey`, `visitBase_inv_fringeKey`). So the
leaving side of every visit reads the string `PQ` and its entering side `PQ^∨` (`itemWord_leaveOf`, `itemWord_enterOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- A key with an orientation is the key of a crossing. -/
theorem RTree.mem_crossingKeys_of_invOf {t : RTree} {k : ℕ} {i : Bool} (h : RTree.invOf k t = some i) :
    k ∈ t.crossingKeys := by
  by_contra hk
  rw [RTree.invOf_of_not_mem t k hk] at h
  cases h

/-- **The orientation read from the trees is that of the only crossing with the key.** -/
theorem headD_invOf_unique : ∀ {ts : List RTree}, (ts.flatMap RTree.keys).Nodup → ∀ {t : RTree}, t ∈ ts → ∀ {k : ℕ}
    {i : Bool}, RTree.invOf k t = some i → (ts.map (RTree.invOf k)).reduceOption.headD false = i
  | [], _, _, ht, _, _, _ => by simp at ht
  | t₀ :: ts, hnd, t, ht, k, i, hi => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    simp only [List.map_cons]
    cases h₀ : RTree.invOf k t₀ with
    | none =>
      rw [List.reduceOption_cons_of_none]
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [h₀] at hi; cases hi
      · exact headD_invOf_unique hnd.2.1 ht hi
    | some j =>
      rw [List.reduceOption_cons_of_some]
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [h₀] at hi; cases hi; rfl
      · exfalso
        have h₁ := RTree.crossingKey_mem_keys _ _ (RTree.mem_crossingKeys_of_invOf h₀)
        have h₂ := RTree.crossingKey_mem_keys _ _ (RTree.mem_crossingKeys_of_invOf hi)
        exact hnd.2.2 k h₁ k (List.mem_flatMap.mpr ⟨t, ht, h₂⟩) rfl

theorem headD_invOf_absent : ∀ {ts : List RTree} {k : ℕ}, (∀ t ∈ ts, RTree.invOf k t = none) →
    (ts.map (RTree.invOf k)).reduceOption.headD false = false
  | [], _, _ => rfl
  | t₀ :: ts, k, h => by
    simp only [List.map_cons]
    rw [h t₀ List.mem_cons_self, List.reduceOption_cons_of_none]
    exact headD_invOf_absent fun t ht => h t (List.mem_cons_of_mem _ ht)

/-- The string an item reads, from its key, side and node and the orientation of its crossing. -/
theorem Record.itemWord_of_inv (s : Record) (it : RItem) {i : Bool}
    (hi : (s.rtrees.map (RTree.invOf it.key)).reduceOption.headD false = i) :
    s.itemWord it = match it.side with
      | some false => WordNode.dualWord (crossWord s.program it.node i)
      | some true => crossWord s.program it.node i
      | none => s.program.word it.node := by
  unfold Record.itemWord; rw [hi]; rfl

/-- The string of an item has the length of the string of its node. -/
theorem Record.itemWord_length (s : Record) (it : RItem) : (s.itemWord it).length = (s.program.word it.node).length := by
  unfold Record.itemWord crossWord
  dsimp only
  split <;> (try split) <;> simp [length_dualWord']

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-! ## The new crossings -/

theorem visitBase_rtrees_vertex {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) :
    (V.vertexTree r v).2 ∈ (V.visitBase r).rtrees := by
  simp only [Record.rtrees, visitBase_vertexTrees, visitBase_stretches, List.mem_append, List.map_map]
  exact Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)

/-- **The crossing above a visited root takes the passage.** -/
theorem visitBase_inv_root (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup)
    (hsk : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) {v : ℕ × RTree}
    (hv : v ∈ r.vertexTrees) (hvis : V.visited r v.1 = true) :
    ((V.visitBase r).rtrees.map (RTree.invOf (V.cornerKey v.1))).reduceOption.headD false = false := by
  refine headD_invOf_unique (V.visitBase_keysNodup hs hk hsk) (visitBase_rtrees_vertex hv) ?_
  rw [vertexTree_snd, if_pos hvis]
  simp [RTree.invOf]

/-- **The crossing on the leg of a visited corner that is no root takes the inverse passage.** -/
theorem visitBase_inv_leaf (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup)
    (hsk : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) {x : ℕ}
    (hx : x < r.graph.count) (hvis : V.visited r x = true) (hr : isRoot r x = false) :
    ((V.visitBase r).rtrees.map (RTree.invOf (V.cornerKey x))).reduceOption.headD false = true := by
  obtain ⟨t, ht, hn⟩ := List.mem_flatMap.mp (hs.leaf_visited x hx hvis hr)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  refine headD_invOf_unique (V.visitBase_keysNodup hs hk hsk) (visitBase_rtrees_vertex hv) ?_
  have hkey := leafKey_name hs hx hvis hr
  have hin : V.cornerKey x ∈ (RTree.dropKey V.kQ v.2).cornerNames.filterMap (V.leafKey r) := by
    rw [RTree.dropKey_cornerNames]
    exact List.mem_filterMap.mpr ⟨_, hn, hkey⟩
  have hnot : V.cornerKey x ∉ (RTree.dropKey V.kQ v.2).crossingKeys := by
    intro hm
    have h₁ := (RTree.dropKey_keys_sublist V.kQ v.2).subset (RTree.crossingKey_mem_keys _ _ hm)
    have h₂ := hs.b_fresh _ (List.mem_flatMap.mpr ⟨v.2, by
      simp only [Record.rtrees, List.mem_append, List.mem_map]; exact Or.inl ⟨v, hv, rfl⟩, h₁⟩)
    unfold cornerKey at h₂; omega
  have hinner : RTree.invOf (V.cornerKey x) (V.innerTree r v.2) = some true :=
    RTree.invOf_visitLeaves_new _ _ _ _ hin hnot
  rw [vertexTree_snd]
  split
  · next hvr =>
    have hne : V.cornerKey v.1 ≠ V.cornerKey x := by
      intro e
      unfold cornerKey at e
      have : v.1 = x := by omega
      rw [← this, isRoot_of_vertex r hv] at hr
      exact Bool.noConfusion hr
    simp only [RTree.invOf, if_neg hne]
    exact hinner
  · exact hinner

/-- **The crossing at the root of a hanging tree on an edge of `F₁` takes the passage.** -/
theorem visitBase_inv_fringe (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup)
    (hsk : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) {e j : ℕ}
    (he : e ∈ V.host r) (hj : j < (stretch r e).length) :
    ((V.visitBase r).rtrees.map (RTree.invOf (V.fringeKey r e j))).reduceOption.headD false = false := by
  unfold stretch at hj
  cases hl : r.stretches.lookup e with
  | none => rw [hl] at hj; simp at hj
  | some l =>
    rw [hl] at hj
    simp only [Option.getD_some] at hj
    have hm := stretch_mem_of_lookup _ e l hl
    refine headD_invOf_unique (V.visitBase_keysNodup hs hk hsk) (crossing_mem_visitBase (V := V) hm he (j := j) hj) ?_
    simp [RTree.invOf]

end WBVisitKeys

end SymPlGH.Paper.Section14Record
