module

public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# Re-rooted trees: nodes, readout leaves and leaves (proof of Lemma 14.23)

Re-rooting a tree at a corner leaf, with a tree attached at the old root leg, keeps the nodes of the program below a
bound (`RTree.nodesBelow_rerootIn`), the readout leaves fitting their strings (`RTree.fit_rerootIn`), and has at
least the leaves of the attached tree (`RTree.leaves_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

theorem mem_ofTrees_rest {P : RTree → Prop} (rest : RForest) (H : RTree) (pre : List RTree)
    (hr : ∀ u ∈ rest.trees, P u) (hH : P H) (hp : ∀ u ∈ pre, P u) : ∀ u ∈ rest.trees ++ H :: pre.reverse, P u := by
  intro u hu
  simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
  rcases hu with hu | rfl | hu
  · exact hr u hu
  · exact hH
  · exact hp u hu

mutual
/-- **Re-rooting keeps the nodes of the program below a bound.** -/
theorem RTree.nodesBelow_rerootIn {b : ℕ} (b' k : ℕ) : ∀ t H : RTree, t.NodesBelow b → H.NodesBelow b →
    (t.rerootIn b' k H).NodesBelow b
  | .equality cs, H, ht, hH => RForest.nodesBelow_rerootIn b' k cs H [] ht hH (by simp)
  | .crossing key p inv c, H, ht, hH => RTree.nodesBelow_rerootIn b' k c _ ht.2 ⟨ht.1, hH⟩
  | .readout _ _ _ _, H, _, hH => hH
  | .corner _, H, _, hH => hH

/-- Re-rooting a forest keeps the nodes of the program below a bound. -/
theorem RForest.nodesBelow_rerootIn {b : ℕ} (b' k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    cs.NodesBelow b → H.NodesBelow b → (∀ u ∈ pre, u.NodesBelow b) → (RForest.rerootIn b' k cs H pre).NodesBelow b
  | .nil, H, _, _, hH, _ => hH
  | .cons t rest, H, pre, hc, hH, hp => by
    simp only [RForest.rerootIn]
    split
    · exact RTree.nodesBelow_rerootIn b' k t _ hc.1 (RForest.nodesBelow_ofTrees _
        (mem_ofTrees_rest rest H pre (fun u hu => (RForest.mem_trees hu).1 b hc.2) hH hp))
    · exact RForest.nodesBelow_rerootIn b' k rest H (t :: pre) hc.2 hH (by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hc.1
        · exact hp u hu)
end

mutual
/-- **Re-rooting keeps the readout leaves fitting their strings.** -/
theorem RTree.fit_rerootIn {ws : WordProgram} (b' k : ℕ) : ∀ t H : RTree, t.ReadoutsFit ws → H.ReadoutsFit ws →
    (t.rerootIn b' k H).ReadoutsFit ws
  | .equality cs, H, ht, hH => RForest.fit_rerootIn b' k cs H [] ht hH (by simp)
  | .crossing key p inv c, H, ht, hH => RTree.fit_rerootIn b' k c _ ht hH
  | .readout _ _ _ _, H, _, hH => hH
  | .corner _, H, _, hH => hH

/-- Re-rooting a forest keeps the readout leaves fitting their strings. -/
theorem RForest.fit_rerootIn {ws : WordProgram} (b' k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    RTree.ReadoutsFit ws (.equality cs) → H.ReadoutsFit ws → (∀ u ∈ pre, u.ReadoutsFit ws) →
      (RForest.rerootIn b' k cs H pre).ReadoutsFit ws
  | .nil, H, _, _, hH, _ => hH
  | .cons t rest, H, pre, hc, hH, hp => by
    simp only [RForest.rerootIn]
    split
    · exact RTree.fit_rerootIn b' k t _ hc.1 (RForest.fit_ofTrees _
        (mem_ofTrees_rest rest H pre (fun u hu => (RForest.mem_trees hu).2.2.1 ws hc.2) hH hp))
    · exact RForest.fit_rerootIn b' k rest H (t :: pre) hc.2 hH (by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hc.1
        · exact hp u hu)
end

mutual
/-- **A re-rooted tree has at least the leaves of the attached tree.** -/
theorem RTree.leaves_rerootIn (b' k : ℕ) : ∀ t H : RTree, H.leaves ≤ (t.rerootIn b' k H).leaves
  | .equality cs, H => RForest.leaves_rerootIn b' k cs H []
  | .crossing key p inv c, H => by
    have := RTree.leaves_rerootIn b' k c (.crossing (b' + key) p (!inv) H)
    simpa [RTree.rerootIn, RTree.leaves] using this
  | .readout _ _ _ _, H => le_refl _
  | .corner _, H => le_refl _

/-- A re-rooted forest has at least the leaves of the attached tree. -/
theorem RForest.leaves_rerootIn (b' k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    H.leaves ≤ (RForest.rerootIn b' k cs H pre).leaves
  | .nil, H, _ => le_refl _
  | .cons t rest, H, pre => by
    simp only [RForest.rerootIn]
    split
    · refine le_trans ?_ (RTree.leaves_rerootIn b' k t _)
      simp only [RTree.leaves, RForest.leaves_ofTrees, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      omega
    · exact RForest.leaves_rerootIn b' k rest H (t :: pre)
end

/-- **The re-rooted tree at a dart**: its nodes lie below a bound and its readout leaves fit when those of the tree
at the dart do, and it has a leaf when that tree is in normal form. -/
theorem rerootAt_facts {r : Record} {ws : WordProgram} {b : ℕ} (B j : ℕ) (hb : (r.treeAt j).2.NodesBelow b)
    (hf : (r.treeAt j).2.ReadoutsFit ws) :
    (r.rerootAt B j).NodesBelow b ∧ (r.rerootAt B j).ReadoutsFit ws ∧
      ((r.treeAt j).2.Normal → 0 < (r.rerootAt B j).leaves) := by
  unfold Record.rerootAt
  split
  · exact ⟨hb, hf, fun hn => hn.leaves_pos⟩
  · refine ⟨RTree.nodesBelow_rerootIn _ _ _ _ hb trivial, RTree.fit_rerootIn _ _ _ _ hf trivial, fun _ => ?_⟩
    have := RTree.leaves_rerootIn B (r.graph.cornerNames.getD j 0) (r.treeAt j).2
      (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0))
    simp only [RTree.leaves] at this
    omega

end SymPlGH.Paper.Section14Record
