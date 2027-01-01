module

public import SymPlGH.Paper.Section14RecordMoveWLPClearShapeFaces

/-!
# The cleared tree of the hub splits (proof of Lemma 14.11)

Every chain of the clearing of a tree (`RTree.bare`) is a leaf, or one crossing over a leaf; so a chain with a corner
leaf is the corner leaf, or one crossing over it (`RTree.bare_chain_shape`). The chains keep the corner leaves of the
tree (`RTree.bare_counts`); so when the tree of the hub has a corner leaf, the first chain after the grafts is the leg
of a corner, and the cleared tree of the hub splits as the move reads it (`LeafPre.wlpClear_hubSplit`). Then the
cleared record is as the move reads it (`LeafPre.wlpClear_leafShape'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- A chain without a corner leaf, a corner leaf, or one crossing over a corner leaf. -/
def ChainShape (c : RTree) : Prop :=
  c.cornerNames = [] ∨ (∃ cz, c = .corner cz) ∨ ∃ k p cz, c = .crossing k p false (.corner cz)

mutual
/-- **The shape of the chains of the clearing.** -/
theorem RTree.bare_chain_shape : ∀ (t : RTree) (acc : Option ℕ) (s : BState), ∀ c ∈ (t.bare acc s).1, ChainShape c
  | .equality .nil, none, s => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact Or.inl rfl
  | .equality .nil, some P, s => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact Or.inl rfl
  | .equality (.cons t rest), acc, s => by
    rw [RTree.bare_equality_cons]
    exact RForest.bare_chain_shape (.cons t rest) acc s
  | .crossing _ p inv c, acc, s => by
    rw [RTree.bare_crossing]
    exact RTree.bare_chain_shape c _ _
  | .readout _ _ _ _, none, s => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact Or.inl rfl
  | .readout _ _ _ _, some P, s => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact Or.inl rfl
  | .corner cz, none, s => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact Or.inr (Or.inl ⟨cz, rfl⟩)
  | .corner cz, some P, s => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact Or.inr (Or.inr ⟨_, _, cz, rfl⟩)

theorem RForest.bare_chain_shape : ∀ (cs : RForest) (acc : Option ℕ) (s : BState),
    ∀ c ∈ (cs.bare acc s).1, ChainShape c
  | .nil, _, _ => by simp [RForest.bare]
  | .cons t rest, acc, s => by
    rw [RForest.bare_cons]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact RTree.bare_chain_shape t acc s c hc
    · exact RForest.bare_chain_shape rest acc _ c hc
end

mutual
theorem RTree.corners_eq_names : ∀ t : RTree, t.corners = t.cornerNames.length
  | .equality cs => RForest.corners_eq_names cs
  | .crossing _ _ _ c => RTree.corners_eq_names c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.corners_eq_names : ∀ cs : RForest, cs.corners = cs.cornerNames.length
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.corners, RForest.cornerNames, List.length_append]
    rw [RTree.corners_eq_names t, RForest.corners_eq_names rest]
end

theorem dropWhile_cons_of_exists {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∃ c ∈ l, p c = false) → ∃ X rest, l.dropWhile p = X :: rest ∧ p X = false
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · rw [List.dropWhile_cons_of_pos ha]
      refine dropWhile_cons_of_exists p l ?_
      obtain ⟨c, hc, hpc⟩ := h
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [ha] at hpc; cases hpc
      · exact ⟨c, hc, hpc⟩
    · rw [List.dropWhile_cons_of_neg ha]
      exact ⟨a, l, rfl, by simpa using ha⟩

variable {r : Record} {d : ℕ}

namespace LeafPre

variable (hP : LeafPre r d)
include hP

/-- **The cleared tree of the hub splits** as the move reads it. -/
theorem wlpClear_hubSplit :
    ∃ U cz th, hubSplit ((wlpClear r d).vertexTreeAt ((wlpClear r d).graph.leafR₂ d)) = some (U, cz, th) := by
  have hc := hP.fromMap
  set x := r.graph.leafR₂ d
  have hcd : ∃ data, r.clearData x = some data := by
    unfold Record.clearData; simp only [show r.hubIndex x < r.vertexTrees.length from hP.hubEntry, ↓reduceDIte]; exact ⟨_, rfl⟩
  obtain ⟨⟨ρ, ch, gp, ws⟩, hcd⟩ := hcd
  obtain ⟨hv, -⟩ := Record.clearVertex_some hcd
  obtain ⟨hi, hρ, hch, -⟩ := Record.clearData_some hcd
  have hw : wlpClear r d = r.clearVertex x := rfl
  rw [hw, Record.clearVertex_graph]
  have hT : (r.clearVertex x).vertexTreeAt x =
      RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty) := by
    unfold Record.vertexTreeAt
    rw [hv, lookup_set_self _ _ hi fun j hj e => ?_]
    · rfl
    have := List.not_of_lt_findIdx hj
    rw [e, hc.sameVertex_self] at this
    cases this
  rw [hT]
  -- some chain carries a corner leaf
  set t₀ := rerootAt r.graph r.freshKey x ρ (r.vertexTrees[r.hubIndex x]'hi).2
  have hcorn : (ch.map RTree.corners).sum = (r.vertexTrees[r.hubIndex x]'hi).2.corners := by
    rw [hch, (RTree.bare_counts t₀ none _).2.2.1, (rerootAt_counts _ _ _ _ _).2.2.1]
  have hex : ∃ c ∈ ch, (fun t : RTree => t.cornerNames.isEmpty) c = false := by
    by_contra hne
    push Not at hne
    have : (ch.map RTree.corners).sum = 0 := by
      refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hn
      have := hne c hc'
      rw [RTree.corners_eq_names]
      simpa using this
    have h0 : 0 < (r.vertexTrees[r.hubIndex x]'hi).2.corners := hP.hubCorners
    omega
  obtain ⟨X, R', hLs, hX⟩ := dropWhile_cons_of_exists _ ch hex
  have hXmem : X ∈ ch := (List.dropWhile_sublist _).subset (by rw [hLs]; exact List.mem_cons_self)
  have hshape := RTree.bare_chain_shape t₀ none (r.program, r.freshKey + r.freshKey) X (by rw [← hch]; exact hXmem)
  rw [hLs]
  rcases hshape with h | ⟨cz, rfl⟩ | ⟨k, p, cz, rfl⟩
  · simp [h] at hX
  · cases R' with
    | nil => exact ⟨none, cz, .nil, rfl⟩
    | cons Y rs => exact ⟨none, cz, RForest.ofTrees (Y :: rs), rfl⟩
  · cases R' with
    | nil => exact ⟨some (k, p, false), cz, .nil, rfl⟩
    | cons Y rs => exact ⟨some (k, p, false), cz, RForest.ofTrees (Y :: rs), rfl⟩

/-- **The cleared record at an unshaded doubled leaf is as the move reads it.** -/
theorem wlpClear_leafShape' (hN : ∀ v ∈ r.vertexTrees, v.2.VertexNormal) : LeafShape (wlpClear r d) d :=
  hP.wlpClear_leafShape hN hP.wlpClear_hubSplit

end LeafPre

end SymPlGH.Paper.Section14Record
