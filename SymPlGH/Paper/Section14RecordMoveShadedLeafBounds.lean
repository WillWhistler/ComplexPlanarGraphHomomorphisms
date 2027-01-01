module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The closed trees of the shaded doubled leaf are small (Lemma 14.22, proof of Lemma 14.23)

The closed tree of an end of degree two of the bigon, in normal form, has the leaves of the tree of that end and of
the hanging trees of the bigon of one side (`sl_closed_leaves`), so at most the leaves of all trees of the record;
a tree in normal form has fewer than four nodes for each leaf, and the equality tensor without legs has one node
(`norm_nodes_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A tree in normal form has fewer than four nodes for each leaf**, or is the equality tensor without legs. -/
theorem norm_nodes_lt (t : RTree) (s : WordProgram × ℕ) {L : ℕ} (hL : t.leaves ≤ L) (h1 : 0 < L) :
    (t.norm s).1.nodes < 4 * L := by
  rcases RTree.norm_normal' t s with h | h
  · rw [h]; simp [RTree.nodes, RForest.nodes]; omega
  · have := h.nodes_lt
    rw [RTree.norm_leaves] at this
    omega

theorem stretchSideSum_le_total (f : RTree → ℕ) (side : Bool) (fs : List (Bool × RTree)) :
    stretchSideSum f side fs ≤ (fs.map fun g => f g.2).sum := by
  induction fs with
  | nil => simp [stretchSideSum]
  | cons g fs ih =>
    rw [stretchSideSum_cons]
    simp only [List.map_cons, List.sum_cons]
    split <;> omega

/-- The leaves of the graft at `P_x`: those of the trees of the left side. -/
theorem xgR_leaves (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    (xgR key p fs).leaves = stretchSideSum RTree.leaves false fs := by
  obtain ⟨-, -, h₃, h₄⟩ := xgR_tally key p fs
  rw [RTree.leaves_eq, h₃, h₄]
  unfold stretchSideSum
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun g _ => (RTree.leaves_eq g.2).symm

/-- The leaves of the graft at `Q_y`: those of the trees of the right side. -/
theorem ygR_leaves (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)) :
    (ygR fs keys nodes).leaves = stretchSideSum RTree.leaves true fs := by
  obtain ⟨-, -, h₃, h₄⟩ := ygR_tally fs keys nodes
  rw [RTree.leaves_eq, h₃, h₄]
  unfold stretchSideSum
  rw [← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun g _ => (RTree.leaves_eq g.2).symm

theorem closedWith_leaves (t g : RTree) : (closedWith t g).leaves = t.leaves + g.leaves := by
  simp [closedWith, RTree.leaves, RForest.leaves]

section Shape

variable {r : Record} {d : ℕ}

/-- The tree of one vertex and the hanging trees of the bigon have at most the leaves of all trees. -/
theorem sl_one_hang_le (h : SLShape r d) {i : ℕ} (hi : i < r.vertexTrees.length) :
    (r.vertexTrees.getD i (0, .equality .nil)).2.leaves +
        (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.leaves).sum ≤ r.treeLeaves := by
  have hsp := Record.stretch_split r d RTree.leaves
  have hrem : (((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).map fun g => g.2.leaves).sum =
      (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.leaves).sum := (h.removed.map _).sum_eq
  have hv : (r.vertexTrees.getD i (0, .equality .nil)).2.leaves ≤ ((r.vertexTrees.map Prod.snd).map RTree.leaves).sum := by
    rw [List.map_map]
    have hm : (r.vertexTrees.getD i (0, .equality .nil)) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨_, hm, rfl⟩)
  unfold Record.treeLeaves
  rw [Record.trees_sum_split]
  omega

/-- **The closed tree of the end `x`** has at most the leaves of all trees. -/
theorem sl_closedX_leaves (h : SLShape r d) (hc : r.graph.slClosedX d = true) :
    (r.slParts d).nx.1.leaves ≤ r.treeLeaves := by
  obtain ⟨hroot, -⟩ := h.closedX hc
  have hvx : (r.sbParts d).vx.1.2 = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 := by
    show (sbRerootAt r.graph r.sbKeyBound _ _).1.2 = _
    unfold sbRerootAt
    split_ifs with hh
    · rfl
    · exact absurd hroot hh
  have e : (r.slParts d).nx.1.leaves = (closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg).leaves := by
    show (RTree.norm (if r.graph.slClosedX d then _ else _) _).1.leaves = _
    rw [_root_.if_pos hc, RTree.norm_leaves]
  rw [e, closedWith_leaves, hvx]
  have hx : (r.sbParts d).xg.leaves ≤ (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.leaves).sum := by
    show (xgR _ _ _).leaves ≤ _
    rw [xgR_leaves]
    exact stretchSideSum_le_total _ _ _
  have := sl_one_hang_le h h.ix_lt
  omega

/-- **The closed tree of the end `y`** has at most the leaves of all trees. -/
theorem sl_closedY_leaves (h : SLShape r d) (hc : r.graph.slClosedY d = true) :
    (r.slParts d).ny.1.leaves ≤ r.treeLeaves := by
  obtain ⟨hroot, -⟩ := h.closedY hc
  have hvy : (r.sbParts d).vy.1.2 = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2 := by
    show (sbRerootAt r.graph r.sbKeyBound _ _).1.2 = _
    unfold sbRerootAt
    split_ifs with hh
    · rfl
    · exact absurd hroot hh
  have e : (r.slParts d).ny.1.leaves = (closedWith (r.sbParts d).vy.1.2 (r.sbParts d).yg).leaves := by
    show (RTree.norm (if r.graph.slClosedY d then _ else _) _).1.leaves = _
    rw [_root_.if_pos hc, RTree.norm_leaves]
  rw [e, closedWith_leaves, hvy]
  have hy : (r.sbParts d).yg.leaves ≤ (((r.sbParts d).J ++ (r.sbParts d).I).map fun g => g.2.leaves).sum := by
    show (ygR _ _ _).leaves ≤ _
    rw [ygR_leaves]
    exact stretchSideSum_le_total _ _ _
  have := sl_one_hang_le h h.iy_lt
  omega

/-- **The closed tree of the leaf** has at most the leaves of all trees. -/
theorem sl_leafTree_leaves (h : SLShape r d) : (r.slLeafTree d).leaves ≤ r.treeLeaves := by
  unfold Record.slLeafTree
  split
  · exact sl_closedY_leaves h (by unfold DartCode.slClosedY; simp_all)
  · exact sl_closedX_leaves h (by unfold DartCode.slClosedX; simp_all)

/-- **The tree of the hub in the final digon** has at most the leaves of all trees. -/
theorem sl_hubTree_leaves (h : SLShape r d) (hf : r.graph.slFinal d = true) :
    (r.slHubTree d).leaves ≤ r.treeLeaves := by
  unfold Record.slHubTree
  split
  · exact sl_closedX_leaves h (by unfold DartCode.slClosedX; simp [hf])
  · exact sl_closedY_leaves h (by unfold DartCode.slClosedY; simp [hf])

end Shape

end SymPlGH.Paper.Section14Record
