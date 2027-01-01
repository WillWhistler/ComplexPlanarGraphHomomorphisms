module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts

/-!
# The counts of the clearing of a vertex whose tree is in normal form (Theorem 14.10, Lemma 14.11)

The bound of `Record.clearVertex_counts` uses only that the tree of the cleared vertex is in normal form or the dead
equality tensor (`Record.clearVertex_counts_hub`), so it holds after a first clearing at another vertex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The counts of the clearing of a vertex whose tree is in normal form or dead.** -/
theorem Record.clearVertex_counts_hub (r : Record) (x : ℕ) (hN : ∀ hi : r.hubIndex x < r.vertexTrees.length, (r.vertexTrees[r.hubIndex x]'hi).2.VertexNormal) :
    (r.clearVertex x).graph = r.graph ∧ (r.clearVertex x).q = r.q ∧
      (r.clearVertex x).vertexTrees.length = r.vertexTrees.length ∧
      (r.clearVertex x).treeCorners = r.treeCorners ∧ (r.clearVertex x).treeReadouts = r.treeReadouts ∧
      (r.clearVertex x).treeLeaves = r.treeLeaves ∧
      (r.clearVertex x).programNodes + 3 * (r.clearVertex x).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 3 * r.treeLeaves := by
  refine ⟨Record.clearVertex_graph r x, Record.clearVertex_q r x, ?_⟩
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]
    exact ⟨rfl, rfl, rfl, rfl, by omega⟩
  | some val =>
    obtain ⟨ρ, ch, gp, ws⟩ := val
    obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some hd
    obtain ⟨hvt, -, -, hpr, -⟩ := Record.clearVertex_some hd
    set v := r.vertexTrees[r.hubIndex x] with hv
    set t₁ := rerootAt r.graph r.freshKey x ρ v.2 with ht₁
    have hc := rerootAt_counts r.graph r.freshKey x ρ v.2
    have hb := RTree.bare_counts t₁ none (r.program, r.freshKey + r.freshKey)
    have hx := RTree.bare_crossings t₁ none (r.program, r.freshKey + r.freshKey)
    rw [← hch] at hb hx
    rw [← hws] at hb
    rw [← ht₁] at hc
    have hmem : v.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨v, List.getElem_mem hi, rfl⟩
    have hle : v.2.leaves ≤ r.treeLeaves := by
      unfold Record.treeLeaves
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have hcrs : v.2.crossings ≤ r.treeCrossings := by
      unfold Record.treeCrossings
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have kc := Record.clearVertex_sum hd hi RTree.crossings (collapse_sum RTree.crossings rfl fun L =>
      (RForest.ofTrees_counts L).1)
    have kr := Record.clearVertex_sum hd hi RTree.readouts (collapse_sum RTree.readouts rfl fun L =>
      (RForest.ofTrees_counts L).2.1)
    have kk := Record.clearVertex_sum hd hi RTree.corners (collapse_sum RTree.corners rfl fun L =>
      (RForest.ofTrees_counts L).2.2.1)
    have kl := Record.clearVertex_sum hd hi RTree.leaves (collapse_sum RTree.leaves rfl leaves_equality_ofTrees)
    rw [← hv] at kc kr kk kl
    have hcr : (ch.map fun t => t.readoutKeys.length).sum = v.2.readoutKeys.length := by
      rw [hb.2.2.2.1, hc.2.1]
    have hcc : (ch.map RTree.corners).sum = v.2.corners := by rw [hb.2.2.1, hc.2.2.1]
    have hcl : (ch.map RTree.leaves).sum = v.2.leaves := by
      rw [RTree.leaves_eq v.2, ← hcc, ← hcr, ← List.sum_map_add]
      congr 1
      exact List.map_congr_left fun t _ => RTree.leaves_eq t
    have hcx : (ch.map RTree.crossings).sum ≤ v.2.corners := by
      have hN' : v.2.VertexNormal := hN hi
      rcases hN' with hnv | hdead
      · unfold RTree.crossings; rw [hc.2.2.1, hc.2.2.2, hnv.emptyEqs] at hx; simpa using hx
      · have ht₁e : t₁ = .equality .nil := by
          rw [ht₁]
          unfold rerootAt
          rw [hdead]
          simp [RTree.cornerNames, RForest.cornerNames]
        rw [hch, ht₁e]
        simp [RTree.bare, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
    have hlv := RTree.leaves_eq v.2
    refine ⟨by rw [hvt, List.length_set], ?_, ?_, ?_, ?_⟩
    · unfold Record.treeCorners; omega
    · unfold Record.treeReadouts
      unfold RTree.readouts at kr ⊢
      omega
    · unfold Record.treeLeaves; omega
    · have hb1 : ws.length ≤ r.program.length + 2 * v.2.crossings + 3 * v.2.readouts := by
        have := hb.1
        simp only at this
        rw [hc.1, hc.2.1] at this
        exact this
      have hlv' : v.2.leaves = v.2.corners + v.2.readouts := hlv
      unfold Record.treeCrossings Record.programNodes
      rw [hpr]
      unfold Record.treeCrossings at hcrs
      omega

end SymPlGH.Paper.Section14Record
