module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvBase

/-!
# The unshaded bigon on records: the trees of the record after the visit (Theorem 14.10, `The diagram`)

The vertex trees after the visit (`WBVisitKeys.vertexTree`) and the hanging trees on the edges of `F₁`
(`WBVisitKeys.stretchAfter`) have the leaves, the corner leaves with their names and the readout leaves of the trees
before; the visit adds one crossing for each visited root, each corner leaf with a key and each hanging tree on an
edge of `F₁`, and removes the crossing `κQ`. So the record after the visit keeps the leaves, the corner and readout
leaves and the number of vertex trees, has at most `|corners| + |vertices| + |hanging trees|` more crossings, and its
trees refer to the program and fit their readouts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.cornerNames_length : ∀ t : RTree, t.cornerNames.length = t.corners
  | .equality cs => RForest.cornerNames_length cs
  | .crossing _ _ _ c => RTree.cornerNames_length c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.cornerNames_length : ∀ cs : RForest, cs.cornerNames.length = cs.corners
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.cornerNames, RForest.corners, List.length_append]
    rw [RTree.cornerNames_length t, RForest.cornerNames_length rest]
end

theorem sum_map_le_of_le {α : Type} (f g : α → ℕ) : ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_refl _
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le_of_le f g l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    omega

theorem sum_map_flatMap {α β : Type} (h : α → List β) (F : β → ℕ) : ∀ l : List α,
    ((l.flatMap h).map F).sum = (l.map fun a => ((h a).map F).sum).sum
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [sum_map_flatMap h F l]

theorem sum_map_add' {α : Type} (f g : α → ℕ) : ∀ l : List α,
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add' f g l]
    omega

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-! ## One tree -/

theorem vertexTree_fst (v : ℕ × RTree) : (V.vertexTree r v).1 = v.1 := rfl

/-- The tree of a vertex without the crossing above its root. -/
def innerTree (t : RTree) : RTree := RTree.visitLeaves (V.leafKey r) V.PQ (RTree.dropKey V.kQ t)

theorem vertexTree_snd (v : ℕ × RTree) : (V.vertexTree r v).2 =
    if V.visited r v.1 then .crossing (V.cornerKey v.1) V.PQ false (V.innerTree r v.2) else V.innerTree r v.2 := rfl

/-- **A quantity that crossings and the visit do not change** is kept by the vertex trees. -/
theorem vertexTree_inv {β : Type} (F : RTree → β) (hc : ∀ k p b t, F (.crossing k p b t) = F t)
    (hv : ∀ t, F (V.innerTree r t) = F t) (v : ℕ × RTree) : F (V.vertexTree r v).2 = F v.2 := by
  rw [vertexTree_snd]
  split
  · rw [hc, hv]
  · rw [hv]

theorem stretchAfter_fst (s : ℕ × List (Bool × RTree)) : (V.stretchAfter r s).1 = s.1 := by
  unfold stretchAfter; split <;> rfl

theorem stretchAfter_length (s : ℕ × List (Bool × RTree)) : (V.stretchAfter r s).2.length = s.2.length := by
  unfold stretchAfter; split <;> simp

/-- **A quantity that crossings do not change** is kept by the hanging trees. -/
theorem stretchAfter_inv {β : Type} (F : RTree → β) (hc : ∀ k p b t, F (.crossing k p b t) = F t)
    (s : ℕ × List (Bool × RTree)) : ((V.stretchAfter r s).2.map Prod.snd).map F = (s.2.map Prod.snd).map F := by
  unfold stretchAfter
  split
  · apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp [List.getElem_mapIdx, hc]
  · rfl

/-! ## All trees -/

/-- **A quantity that crossings and the visit do not change** is kept by the trees of the record. -/
theorem visitBase_trees_map {β : Type} (F : RTree → β) (hc : ∀ k p b t, F (.crossing k p b t) = F t)
    (hv : ∀ t, F (V.innerTree r t) = F t) : (V.visitBase r).trees.map F = r.trees.map F := by
  simp only [Record.trees, visitBase_vertexTrees, visitBase_stretches, List.map_append]
  congr 1
  · simp only [List.map_map]
    exact List.map_congr_left fun v _ => V.vertexTree_inv r F hc hv v
  · simp only [List.map_flatMap, List.flatMap_map]
    congr 1
    funext s
    exact V.stretchAfter_inv r F hc s

theorem innerTree_leaves (t : RTree) : (V.innerTree r t).leaves = t.leaves := by
  simp only [innerTree, RTree.visitLeaves_leaves, RTree.dropKey_leaves]

theorem innerTree_corners (t : RTree) : (V.innerTree r t).corners = t.corners := by
  simp only [innerTree, RTree.visitLeaves_corners, RTree.dropKey_corners]

theorem innerTree_readoutKeys (t : RTree) : (V.innerTree r t).readoutKeys = t.readoutKeys := by
  simp only [innerTree, RTree.visitLeaves_readoutKeys, RTree.dropKey_readoutKeys]

theorem innerTree_cornerNames (t : RTree) : (V.innerTree r t).cornerNames = t.cornerNames := by
  simp only [innerTree, RTree.visitLeaves_cornerNames, RTree.dropKey_cornerNames]

theorem innerTree_readoutLeaves (t : RTree) : (V.innerTree r t).readoutLeaves = t.readoutLeaves := by
  simp only [innerTree, RTree.visitLeaves_readoutLeaves, RTree.dropKey_readoutLeaves]

theorem visitBase_treeLeaves : (V.visitBase r).treeLeaves = r.treeLeaves := by
  unfold Record.treeLeaves
  rw [V.visitBase_trees_map r RTree.leaves (fun _ _ _ _ => rfl) (V.innerTree_leaves r)]

theorem visitBase_treeCorners : (V.visitBase r).treeCorners = r.treeCorners := by
  unfold Record.treeCorners
  rw [V.visitBase_trees_map r RTree.corners (fun _ _ _ _ => rfl) (V.innerTree_corners r)]

theorem visitBase_treeReadouts : (V.visitBase r).treeReadouts = r.treeReadouts := by
  unfold Record.treeReadouts
  rw [V.visitBase_trees_map r RTree.readouts (fun _ _ _ _ => rfl)
    (fun t => by simp only [RTree.readouts, V.innerTree_readoutKeys r])]

/-- **A property kept by crossings by `PQ` and by the visit of a vertex tree** holds of all trees after the visit
when it holds of all trees before. -/
theorem visitBase_trees_forall (P : RTree → Prop) (hv : ∀ v ∈ r.vertexTrees, P v.2 → P (V.vertexTree r v).2)
    (hs : ∀ k t, P t → P (.crossing k V.PQ false t)) (h : ∀ t ∈ r.trees, P t) :
    ∀ t ∈ (V.visitBase r).trees, P t := by
  intro t ht
  simp only [Record.trees, visitBase_vertexTrees, visitBase_stretches, List.mem_append, List.mem_map,
    List.mem_flatMap] at ht
  rcases ht with ⟨v, ⟨w, hw, rfl⟩, rfl⟩ | ⟨s', ⟨s, hs₀, rfl⟩, u, hu, rfl⟩
  · exact hv w hw (h w.2 (by simp only [Record.trees, List.mem_append, List.mem_map]; exact Or.inl ⟨w, hw, rfl⟩))
  · have hold : ∀ u ∈ s.2, P u.2 := fun u hu => h u.2 (by
      simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inr ⟨s, hs₀, u, hu, rfl⟩)
    unfold stretchAfter at hu
    split at hu
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      simp only [List.getElem_mapIdx]
      exact hs _ _ (hold _ (List.getElem_mem _))
    · exact hold u hu

/-! ## The crossings -/

theorem vertexTree_crossings_le (v : ℕ × RTree) :
    (V.vertexTree r v).2.crossings ≤ v.2.crossings + v.2.corners + 1 := by
  have h₁ : (V.innerTree r v.2).crossings ≤ v.2.crossings + v.2.corners := by
    simp only [innerTree, RTree.visitLeaves_crossings, RTree.dropKey_cornerNames]
    have := RTree.dropKey_crossings_le V.kQ v.2
    have := List.length_filterMap_le (fun x => V.leafKey r x) v.2.cornerNames
    rw [RTree.cornerNames_length] at this
    omega
  rw [vertexTree_snd]
  split
  · simp only [RTree.crossings, RTree.crossingKeys, List.length_cons] at h₁ ⊢; omega
  · omega

theorem stretchAfter_crossings_le (s : ℕ × List (Bool × RTree)) :
    (((V.stretchAfter r s).2.map Prod.snd).map RTree.crossings).sum ≤
      ((s.2.map Prod.snd).map RTree.crossings).sum + s.2.length := by
  unfold stretchAfter
  split
  · have e : ((s.2.mapIdx fun j t => (t.1, RTree.crossing (V.fringeKey r s.1 j) V.PQ false t.2)).map
        Prod.snd).map RTree.crossings = s.2.map fun t => t.2.crossings + 1 := by
      apply List.ext_getElem (by simp)
      intro j h₁ h₂
      simp [List.getElem_mapIdx, RTree.crossings, RTree.crossingKeys]
    simp only
    rw [e, sum_map_add' (fun t : Bool × RTree => t.2.crossings) (fun _ => 1)]
    simp [List.map_map, Function.comp_def]
  · omega

/-- **The record after the visit has at most one more crossing for each corner leaf, each vertex and each hanging
tree.** -/
theorem visitBase_treeCrossings_le :
    (V.visitBase r).treeCrossings ≤ r.treeCrossings + r.treeCorners + r.vertexTrees.length + r.hangCount := by
  unfold Record.treeCrossings Record.treeCorners Record.hangCount
  simp only [Record.trees, visitBase_vertexTrees, visitBase_stretches, List.map_append, List.sum_append]
  have hv : ((r.vertexTrees.map (V.vertexTree r)).map Prod.snd |>.map RTree.crossings).sum ≤
      ((r.vertexTrees.map Prod.snd).map RTree.crossings).sum + ((r.vertexTrees.map Prod.snd).map RTree.corners).sum +
        r.vertexTrees.length := by
    simp only [List.map_map]
    have := sum_map_le_of_le (RTree.crossings ∘ Prod.snd ∘ V.vertexTree r)
      (fun v : ℕ × RTree => (v.2.crossings + v.2.corners) + 1) r.vertexTrees
      (fun v _ => V.vertexTree_crossings_le r v)
    rw [sum_map_add', sum_map_add'] at this
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
    exact this
  have hs : (((r.stretches.map (V.stretchAfter r)).flatMap fun s => s.2.map Prod.snd).map RTree.crossings).sum ≤
      ((r.stretches.flatMap fun s => s.2.map Prod.snd).map RTree.crossings).sum +
        (r.stretches.map fun s => s.2.length).sum := by
    rw [sum_map_flatMap, sum_map_flatMap, List.map_map]
    have := sum_map_le_of_le _ (fun s : ℕ × List (Bool × RTree) => ((s.2.map Prod.snd).map RTree.crossings).sum +
      s.2.length) r.stretches (fun s _ => V.stretchAfter_crossings_le r s)
    rw [sum_map_add'] at this
    exact this
  have hc : ((r.stretches.flatMap fun s => s.2.map Prod.snd).map RTree.corners).sum ≥ 0 := Nat.zero_le _
  omega

/-! ## The trees on the program -/

theorem vertexTree_nodesBelow {b : ℕ} (hP : V.PQ < b) (v : ℕ × RTree) (h : v.2.NodesBelow b) :
    (V.vertexTree r v).2.NodesBelow b := by
  have hi : (V.innerTree r v.2).NodesBelow b :=
    RTree.visitLeaves_nodesBelow _ _ hP _ (RTree.dropKey_nodesBelow _ _ h)
  rw [vertexTree_snd]
  split
  · exact ⟨hP, hi⟩
  · exact hi

theorem visitBase_treesBelow (hP : V.PQ < r.program.length)
    (h : ∀ t ∈ r.trees, t.NodesBelow r.program.length) :
    ∀ t ∈ (V.visitBase r).trees, t.NodesBelow r.program.length :=
  V.visitBase_trees_forall r _ (fun v _ hv => V.vertexTree_nodesBelow r hP v hv) (fun _ _ ht => ⟨hP, ht⟩) h

theorem visitBase_fit {ws : WordProgram} (h : ∀ t ∈ r.trees, t.ReadoutsFit ws) :
    ∀ t ∈ (V.visitBase r).trees, t.ReadoutsFit ws := by
  refine V.visitBase_trees_forall r _ (fun v _ hv => ?_) (fun _ _ ht => ht) h
  have hi : (V.innerTree r v.2).ReadoutsFit ws := RTree.visitLeaves_fit _ _ _ (RTree.dropKey_fit _ _ hv)
  rw [vertexTree_snd]
  split
  · exact hi
  · exact hi

theorem innerTree_nil : V.innerTree r (.equality .nil) = .equality .nil := rfl

/-- **Every vertex tree after the visit has a leaf, or is a leg that ends nowhere**, when the tree of every visited
root has a leaf. -/
theorem visitBase_vertexLeaves (hroot : ∀ v ∈ r.vertexTrees, V.visited r v.1 = true → 0 < v.2.leaves)
    (h : ∀ v ∈ r.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil) :
    ∀ v ∈ (V.visitBase r).vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil := by
  intro v hv
  simp only [visitBase_vertexTrees, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hl : (V.vertexTree r w).2.leaves = w.2.leaves :=
    V.vertexTree_inv r RTree.leaves (fun _ _ _ _ => rfl) (V.innerTree_leaves r) w
  by_cases hvis : V.visited r w.1 = true
  · exact Or.inl (by rw [hl]; exact hroot w hw hvis)
  · rcases h w hw with h' | h'
    · exact Or.inl (by rw [hl]; exact h')
    · right
      rw [vertexTree_snd, if_neg hvis, h']
      rfl

theorem visitBase_stretches_fst : (V.visitBase r).stretches.map Prod.fst = r.stretches.map Prod.fst := by
  simp only [visitBase_stretches, List.map_map]
  exact List.map_congr_left fun s _ => V.stretchAfter_fst r s

theorem visitBase_hangCount : (V.visitBase r).hangCount = r.hangCount := by
  unfold Record.hangCount
  simp only [visitBase_stretches, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => V.stretchAfter_length r s

end WBVisitKeys

end SymPlGH.Paper.Section14Record
