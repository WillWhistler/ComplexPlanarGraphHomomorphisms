module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts
public import SymPlGH.Paper.Section14RecordMoveWLPClear

/-!
# The crossings after the clearing of one vertex of a record (proof of Lemma 14.23)

The clearing of the tree of a vertex (`Record.clearVertex`) replaces the tree of the vertex by its chains; with the
trees in normal form each chain has at most one crossing for each of its corner leaves (`RTree.bare_crossings`), so
the crossings of the trees grow by at most the corner leaves of the cleared tree, at most the leaves of the trees
(`Record.clearVertex_treeCrossings_le`, and `wlpClear_treeCrossings_le` for the clearing before the unshaded doubled
leaf).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The clearing of a vertex adds at most one crossing for each leaf of the trees.** -/
theorem Record.clearVertex_treeCrossings_le (r : Record) (x : ℕ) (hN : r.TreesNormal) :
    (r.clearVertex x).treeCrossings ≤ r.treeCrossings + r.treeLeaves := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; omega
  | some val =>
    obtain ⟨ρ, ch, gp, ws⟩ := val
    obtain ⟨hi, hρ, hch, -⟩ := Record.clearData_some hd
    set v := r.vertexTrees[r.hubIndex x] with hv
    set t₁ := rerootAt r.graph r.freshKey x ρ v.2 with ht₁
    have hc := rerootAt_counts r.graph r.freshKey x ρ v.2
    have hx := RTree.bare_crossings t₁ none (r.program, r.freshKey + r.freshKey)
    rw [← hch] at hx
    rw [← ht₁] at hc
    have hmem : v.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨v, List.getElem_mem hi, rfl⟩
    have hle : v.2.leaves ≤ r.treeLeaves := by
      unfold Record.treeLeaves
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have kc := Record.clearVertex_sum hd hi RTree.crossings (collapse_sum RTree.crossings rfl fun L =>
      (RForest.ofTrees_counts L).1)
    rw [← hv] at kc
    have hcx : (ch.map RTree.crossings).sum ≤ v.2.corners := by
      rcases TreesNormal.mem hN v.2 hmem with hnv | hdead
      · unfold RTree.crossings; rw [hc.2.2.1, hc.2.2.2, hnv.emptyEqs] at hx; simpa using hx
      · have ht₁e : t₁ = .equality .nil := by
          rw [ht₁]
          unfold rerootAt
          rw [hdead]
          simp [RTree.cornerNames, RForest.cornerNames]
        rw [hch, ht₁e]
        simp [RTree.bare, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
    have hlv := RTree.leaves_eq v.2
    unfold Record.treeCrossings
    omega

/-- **The clearing before the unshaded doubled leaf adds at most one crossing for each leaf of the trees.** -/
theorem wlpClear_treeCrossings_le (r : Record) (d : ℕ) (hN : r.TreesNormal) :
    (wlpClear r d).treeCrossings ≤ r.treeCrossings + r.treeLeaves :=
  Record.clearVertex_treeCrossings_le r _ hN

end SymPlGH.Paper.Section14Record
