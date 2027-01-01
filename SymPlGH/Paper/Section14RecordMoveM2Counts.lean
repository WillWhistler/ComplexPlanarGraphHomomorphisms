module

public import SymPlGH.Paper.Section14RecordMoveM2Trees
public import SymPlGH.Paper.Section14RecordP1Counts

/-!
# The counts of the contraction (Lemma 14.23)

The string of the interval of a contraction has two pieces for each crossing and one for each readout leaf of the
trees of the interval, and a dual for at most every crossing (`RTree.pieces_le`): at most three nodes of the program
for every node of these trees. The trees of the interval are trees of the record, the tree of `z` one of its vertex
trees (`Record.m2Interval_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

theorem dualCount_append (a b : List (ℕ × Bool)) : dualCount (a ++ b) = dualCount a + dualCount b := by
  simp [dualCount, List.filter_append]

mutual
/-- **The pieces of a tree and their duals are at most three for each node.** -/
theorem RTree.pieces_le : ∀ t : RTree, t.pieces.length + dualCount t.pieces ≤ 3 * t.nodes
  | .equality cs => by
    have := RForest.pieces_le cs
    simp only [RTree.pieces, RTree.nodes]; omega
  | .crossing _ p inv c => by
    have := RTree.pieces_le c
    simp only [RTree.pieces, RTree.nodes]
    rw [show (p, !inv) :: (c.pieces ++ [(p, inv)]) = [(p, !inv)] ++ c.pieces ++ [(p, inv)] by simp,
      dualCount_append, dualCount_append]
    have e : dualCount [(p, !inv)] + dualCount [(p, inv)] = 1 := by cases inv <;> rfl
    simp only [List.length_append, List.length_singleton]
    omega
  | .readout _ _ _ _ => by simp [RTree.pieces, RTree.nodes, dualCount]
  | .corner _ => by simp [RTree.pieces, RTree.nodes, dualCount]

/-- The pieces of a forest and their duals are at most three for each node. -/
theorem RForest.pieces_le : ∀ cs : RForest, cs.pieces.length + dualCount cs.pieces ≤ 3 * cs.nodes
  | .nil => by simp [RForest.pieces, RForest.nodes, dualCount]
  | .cons t rest => by
    have h₁ := RTree.pieces_le t
    have h₂ := RForest.pieces_le rest
    simp only [RForest.pieces, RForest.nodes, List.length_append, dualCount_append]
    omega
end

/-- The pieces of an interval and their duals are at most three for each node of its trees. -/
theorem intervalPieces_le (fs : List (Bool × RTree)) :
    (intervalPieces fs).length + dualCount (intervalPieces fs) ≤ 3 * (fs.map fun f => f.2.nodes).sum := by
  induction fs with
  | nil => simp [intervalPieces, dualCount]
  | cons f fs ih =>
    have := RTree.pieces_le f.2
    simp only [intervalPieces, List.flatMap_cons, List.length_append, dualCount_append, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem sum_le_of_sublist {l l' : List RTree} (h : l.Sublist l') (f : RTree → ℕ) :
    (l.map f).sum ≤ (l'.map f).sum := (h.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- **A crossing over a tree writes at most three nodes** in its normal form. -/
theorem crossOn_program_le (key p : ℕ) (inv : Bool) (t : RTree) (s : WordProgram × ℕ) :
    (RTree.crossOn key p inv t s).2.1.1.length ≤ s.1.length + 3 := by
  match t with
  | .equality .nil => simp [RTree.crossOn]
  | .equality (.cons _ _) => simp [RTree.crossOn]
  | .corner _ => simp [RTree.crossOn]
  | .readout _ _ _ _ => simp [RTree.crossOn, absorbNodes]; split <;> simp
  | .crossing _ p₂ inv₂ _ =>
    simp only [RTree.crossOn, mergeNodes]
    split_ifs <;> simp

/-- **The normal form of the merged tree writes at most three nodes**, the trees of the two neighbours being in
normal form. -/
theorem m2Raw_norm_program_le (K₀ Y : ℕ) {tx tx' : RTree} (h₁ : tx.Normal) (h₂ : tx'.Normal)
    (s : WordProgram × ℕ) : ((m2Raw K₀ Y tx tx').norm s).2.1.1.length ≤ s.1.length + 3 := by
  simp only [m2Raw, RTree.norm, RForest.norm, RTree.norm_of_normal tx s h₁]
  rw [RTree.norm_of_normal tx' _ h₂]
  exact crossOn_program_le K₀ Y false tx s

/-- A tree in normal form, or a leg that ends nowhere, keeps the program in its normal form. -/
theorem RTree.norm_prog_of_normal_or_dead {t : RTree} (h : t.Normal ∨ t = .equality .nil) (s : WordProgram × ℕ) :
    (t.norm s).2.1 = s := by
  rcases h with h | rfl
  · rw [RTree.norm_of_normal t s h]
  · simp [RTree.norm, RForest.norm]

/-- **The merged tree in normal form writes at most three nodes**, the trees of the two neighbours being in normal
form or legs that end nowhere. -/
theorem m2Merge_norm_program_le (ps : List (ℕ × Bool)) (K₀ Y : ℕ) {tx tx' : RTree}
    (h₁ : tx.Normal ∨ tx = .equality .nil) (h₂ : tx'.Normal ∨ tx' = .equality .nil) (s : WordProgram × ℕ) :
    ((m2Merge ps K₀ Y tx tx').norm s).2.1.1.length ≤ s.1.length + 3 := by
  unfold m2Merge
  split_ifs with hp
  · simp only [RTree.norm, RForest.norm]
    rw [RTree.norm_prog_of_normal_or_dead h₁, RTree.norm_prog_of_normal_or_dead h₂]
    omega
  · simp only [m2Raw, RTree.norm, RForest.norm]
    rw [RTree.norm_prog_of_normal_or_dead h₂]
    rcases h₁ with hn | rfl
    · rw [RTree.norm_of_normal tx s hn]
      exact crossOn_program_le K₀ Y false tx s
    · simp only [RTree.norm, RForest.norm]
      exact crossOn_program_le K₀ Y false _ s

namespace Record

variable (r : Record)

/-- The nodes of the stretch of a dart are nodes of the trees of the record. -/
theorem stretch_nodes_le (i : ℕ) : ((r.stretchOf i).map fun f => f.2.nodes).sum ≤ r.treeNodes := by
  rw [treeNodes_eq_sum]
  unfold stretchOf
  cases h : r.stretches.lookup i with
  | none => simp
  | some s =>
    have hm : (i, s) ∈ r.stretches := by
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
      rw [e]; simp
    have hsub : (s.map Prod.snd).Sublist r.trees := by
      unfold trees
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      rw [List.flatMap_def]
      exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun s => s.2.map Prod.snd) hm)
    have := sum_le_of_sublist hsub RTree.nodes
    simpa [List.map_map, Function.comp_def] using this

/-- The tree of the vertex of a dart has at most one node more than the trees of the record. -/
theorem treeAt_nodes_le (j : ℕ) : (r.treeAt j).2.nodes ≤ r.treeNodes + 1 := by
  rw [treeNodes_eq_sum]
  unfold treeAt
  cases h : r.vertexTrees.find? (fun v => r.atVertex v.1 j) with
  | none => simp [RTree.nodes, RForest.nodes]
  | some v =>
    have hv : v ∈ r.vertexTrees := List.mem_of_find?_eq_some h
    have : v.2 ∈ r.trees := by unfold trees; exact List.mem_append_left _ (List.mem_map_of_mem hv)
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := RTree.nodes) this)
    simp only [Option.getD_some]
    omega

/-- **The pieces of the interval of a contraction and their duals**: at most nine for every node of the trees of the
record, and three. -/
theorem m2Interval_pieces_le (z : ℕ) :
    (intervalPieces (r.m2Interval z)).length + dualCount (intervalPieces (r.m2Interval z)) ≤
      9 * r.treeNodes + 3 := by
  have h := intervalPieces_le (r.m2Interval z)
  have h₁ := r.stretch_nodes_le (r.graph.R z)
  have h₂ := r.stretch_nodes_le (r.graph.L z)
  have h₃ := r.treeAt_nodes_le z
  unfold m2Interval at h ⊢
  split_ifs at h ⊢ <;>
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.append_nil] at h ⊢ <;> omega

end Record

/-- **The program after the contraction**: the program of the merged tree in normal form, after the string of the
interval. -/
theorem m2Core_program_counts {r r' : Record} {d : ℕ} (h : m2Core r d = some r') :
    r'.program = ((m2Merge (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
      (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2
      (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)))
      (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d))))).norm
      ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)).2.1.1 := by
  simp only [m2Core, Option.some.injEq] at h
  rw [← h]

/-- **The contraction writes at most `9 T + 5` nodes of the program**, `T` the nodes of the trees, when the trees
of the two neighbours are in normal form or legs that end nowhere after re-rooting. -/
theorem m2Core_program_le {r r' : Record} {d : ℕ} (h : m2Core r d = some r') (hB : Backward r.program)
    (hn₁ : (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d))).Normal ∨
      r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)) = .equality .nil)
    (hn₂ : (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))).Normal ∨
      r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d))) = .equality .nil)
    (hps : ∀ x ∈ intervalPieces (r.m2Interval (r.m2z d)), x.1 < r.program.length) :
    r'.programNodes ≤ r.programNodes + 9 * r.treeNodes + 5 := by
  have h₁ := m2Merge_norm_program_le (intervalPieces (r.m2Interval (r.m2z d))) (2 * r.keyBound)
    (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).2 hn₁ hn₂
    ((m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1, 2 * r.keyBound + 1)
  have h₃ := r.m2Interval_pieces_le (r.m2z d)
  have h₂ : (m2Write r.program (intervalPieces (r.m2Interval (r.m2z d)))).1.length ≤
      r.program.length + 9 * r.treeNodes + 2 := by
    unfold m2Write
    split_ifs with hne
    · simp only; omega
    · have := (writePieces_spec hB _ hne hps).2.2.2.2
      omega
  unfold Record.programNodes
  rw [m2Core_program_counts h]
  simp only at h₁
  omega

theorem length_cupChain_counts (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ), (cupChain ws ps a i n).length = ps.length
  | [], _, _, _ => rfl
  | p :: ps, a, i, n => by simp [cupChain, length_cupChain_counts ws ps]

theorem length_pieceNodes_counts (ws : WordProgram) : ∀ ps : List (ℕ × Bool), (pieceNodes ws ps).length = ps.length
  | [] => rfl
  | x :: ps => by simp [pieceNodes, length_pieceNodesFrom]

/-- **The contraction writes two expression nodes for each piece of the interval.** -/
theorem m2Core_exprs_le {r r' : Record} {d : ℕ} (h : m2Core r d = some r') :
    r'.exprNodes ≤ r.exprNodes + 18 * r.treeNodes + 6 := by
  have h₃ := r.m2Interval_pieces_le (r.m2z d)
  simp only [m2Core, Option.some.injEq] at h
  rw [← h]
  simp only [Record.exprNodes, List.length_append, length_cupChain_counts]
  simp only [length_pieceNodes_counts]
  omega

/-! ## Corners and readout leaves after re-rooting -/

theorem RForest.corners_ofTrees_m2 : ∀ ts : List RTree, (RForest.ofTrees ts).corners = (ts.map RTree.corners).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.corners, RForest.corners_ofTrees_m2 ts]

theorem RForest.corners_trees_m2 : ∀ cs : RForest, (cs.trees.map RTree.corners).sum = cs.corners
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.corners, RForest.corners_trees_m2 rest]

theorem RForest.readouts_ofTrees_m2 :
    ∀ ts : List RTree, (RForest.ofTrees ts).readoutKeys.length = (ts.map fun t => t.readoutKeys.length).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.readoutKeys, RForest.readouts_ofTrees_m2 ts]

theorem RForest.readouts_trees_m2 :
    ∀ cs : RForest, (cs.trees.map fun t => t.readoutKeys.length).sum = cs.readoutKeys.length
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.readoutKeys, RForest.readouts_trees_m2 rest]

mutual
/-- **Re-rooting at a corner leaf trades it for the attached part**: as many corner leaves, the leaf of the new root
traded for those of the attached part. -/
theorem RTree.corners_rerootIn_counts (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    (t.rerootIn b k H).corners + 1 = t.corners + H.corners
  | .equality cs, H, hk => by
    simp only [RTree.rerootIn, RTree.corners]
    have := RForest.corners_rerootIn_counts b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa using this
  | .crossing key p inv c, H, hk => by
    simp only [RTree.rerootIn, RTree.corners]
    have := RTree.corners_rerootIn_counts b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.corners] using this
  | .readout _ _ _ _, _, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => by simp [RTree.rerootIn, RTree.corners]; omega

/-- Re-rooting at an equality tensor trades the leaf of the new root for the attached part. -/
theorem RForest.corners_rerootIn_counts (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames →
      (RForest.rerootIn b k cs H pre).corners + 1 = cs.corners + H.corners + (pre.map RTree.corners).sum
  | .nil, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    split_ifs with hkt
    · rw [RTree.corners_rerootIn_counts b k t _ hkt]
      simp only [RTree.corners, RForest.corners_ofTrees_m2, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, List.map_reverse, List.sum_reverse, RForest.corners_trees_m2, RForest.corners]
      omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      rw [RForest.corners_rerootIn_counts b k rest H (t :: pre) hkr]
      simp only [RForest.corners, List.map_cons, List.sum_cons]
      omega
end

mutual
/-- **Re-rooting keeps the readout leaves**, with those of the attached part. -/
theorem RTree.readouts_rerootIn (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    (t.rerootIn b k H).readoutKeys.length = t.readoutKeys.length + H.readoutKeys.length
  | .equality cs, H, hk => by
    simp only [RTree.rerootIn, RTree.readoutKeys]
    have := RForest.readouts_rerootIn b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa using this
  | .crossing key p inv c, H, hk => by
    simp only [RTree.rerootIn, RTree.readoutKeys]
    have := RTree.readouts_rerootIn b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.readoutKeys] using this
  | .readout _ _ _ _, _, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => by simp [RTree.rerootIn, RTree.readoutKeys]

/-- Re-rooting at an equality tensor keeps the readout leaves. -/
theorem RForest.readouts_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    k ∈ cs.cornerNames →
      (RForest.rerootIn b k cs H pre).readoutKeys.length =
        cs.readoutKeys.length + H.readoutKeys.length + (pre.map fun t => t.readoutKeys.length).sum
  | .nil, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    split_ifs with hkt
    · rw [RTree.readouts_rerootIn b k t _ hkt]
      simp only [RTree.readoutKeys, RForest.readouts_ofTrees_m2, List.map_append, List.map_cons, List.sum_append,
        List.sum_cons, List.map_reverse, List.sum_reverse, RForest.readouts_trees_m2, RForest.readoutKeys,
        List.length_append]
      omega
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      rw [RForest.readouts_rerootIn b k rest H (t :: pre) hkr]
      simp only [RForest.readoutKeys, List.map_cons, List.sum_cons, List.length_append]
      omega
end

end SymPlGH.Paper.Section14Record
