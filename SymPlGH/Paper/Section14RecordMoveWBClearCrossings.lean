module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCountsHub
public import SymPlGH.Paper.Section14RecordMoveClearVertexSpotSecond
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvCounts
public import SymPlGH.Paper.Section14RecordMoveWBClearHubNormal

/-!
# The crossings and leaves of the two cleared trees (proof of Lemma 14.23)

The clearing at the corner `x` of a vertex whose tree has `l` leaves and `c` crossings leaves at most `l` crossings
in place of the `c` (`clearVertex_crossings_local`). Two trees of the vertices of a record in normal form have at most
`λ` leaves together, and twice their leaves, with the crossings of the record, are at most `2λ` and their crossings
(`two_trees_bound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The clearing at `x` leaves at most as many crossings in place of those of the tree as the tree has leaves.** -/
theorem clearVertex_crossings_local {r : Record} {x : ℕ} (hs : ClearSpot r x) :
    (r.clearVertex x).treeCrossings + (r.hubTree x).crossings ≤ r.treeCrossings + (r.hubTree x).leaves := by
  have hi := hs.hub_lt
  have hd := Record.clearData_eq hi
  set v := r.vertexTrees[r.hubIndex x] with hv
  have hvt : r.hubTree x = v.2 := by
    unfold Record.hubTree; rw [Record.hubRec_eq hi]
  set t₁ := rerootAt r.graph r.freshKey x (r.hubRoot x) v.2 with ht₁
  have hc := rerootAt_counts r.graph r.freshKey x (r.hubRoot x) v.2
  have hx := RTree.bare_crossings t₁ none (r.program, r.freshKey + r.freshKey)
  have hcv : (r.cvTree x) = t₁ := by
    unfold Record.cvTree; rw [hvt]
  have hst : r.cvState = (r.program, r.freshKey + r.freshKey) := rfl
  have kc := Record.clearVertex_sum hd hi RTree.crossings (collapse_sum RTree.crossings rfl fun L =>
    (RForest.ofTrees_counts L).1)
  rw [← hv] at kc
  have hcx : ((((r.cvTree x).bare none r.cvState).1).map RTree.crossings).sum ≤ v.2.corners := by
    rw [hcv, hst]
    have hN' : v.2.VertexNormal := hvt ▸ hs.hubNormal
    rcases hN' with hnv | hdead
    · unfold RTree.crossings; rw [hc.2.2.1, hc.2.2.2, hnv.emptyEqs] at hx; simpa using hx
    · have ht₁e : t₁ = .equality .nil := by
        rw [ht₁]
        unfold rerootAt
        rw [hdead]
        simp [RTree.cornerNames, RForest.cornerNames]
      rw [ht₁e]
      simp [RTree.bare, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
  have hlv := RTree.leaves_eq v.2
  unfold Record.treeCrossings
  rw [hvt]
  omega

/-- A tree of the vertex at index `j`, in the trees of the record. -/
theorem trees_getElem_vertex {r : Record} {j : ℕ} (hj : j < r.vertexTrees.length) (f : RTree → ℕ) :
    ∃ hj' : j < (r.trees.map f).length, (r.trees.map f)[j] = f (r.vertexTrees[j]).2 := by
  have hlt : j < r.trees.length := by
    simp only [Record.trees, List.length_append, List.length_map]; omega
  refine ⟨by simpa using hlt, ?_⟩
  simp only [List.getElem_map, Record.trees]
  rw [List.getElem_append_left (by simpa using hj)]
  simp

/-- **Two trees of vertices of a record in normal form**: their leaves are at most those of the record, and twice
their leaves with the crossings of the record at most twice the leaves of the record and their crossings. -/
theorem two_trees_bound {r : Record} (hN : r.TreesNormal) {j k : ℕ} (hj : j < r.vertexTrees.length)
    (hk : k < r.vertexTrees.length) (hjk : j ≠ k) :
    (r.vertexTrees[j]).2.leaves + (r.vertexTrees[k]).2.leaves ≤ r.treeLeaves ∧
      2 * ((r.vertexTrees[j]).2.leaves + (r.vertexTrees[k]).2.leaves) + r.treeCrossings ≤
        2 * r.treeLeaves + (r.vertexTrees[j]).2.crossings + (r.vertexTrees[k]).2.crossings := by
  obtain ⟨hj₁, ej₁⟩ := trees_getElem_vertex hj RTree.leaves
  obtain ⟨hk₁, ek₁⟩ := trees_getElem_vertex hk RTree.leaves
  have h₁ := two_le_sum (r.trees.map RTree.leaves) j k hj₁ hk₁ hjk
  rw [ej₁, ek₁] at h₁
  set dd : RTree → ℕ := fun t => 2 * t.leaves - t.crossings with hdd
  obtain ⟨hj₂, ej₂⟩ := trees_getElem_vertex hj dd
  obtain ⟨hk₂, ek₂⟩ := trees_getElem_vertex hk dd
  have h₂ := two_le_sum (r.trees.map dd) j k hj₂ hk₂ hjk
  rw [ej₂, ek₂] at h₂
  have hsum : ∀ L : List RTree, (∀ t ∈ L, t.VertexNormal) →
      (L.map dd).sum + (L.map RTree.crossings).sum = 2 * (L.map RTree.leaves).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons t L ih =>
      have ht : t.crossings ≤ 2 * t.leaves := by
        rcases hL t List.mem_cons_self with hn | rfl
        · have := hn.crossings_le; omega
        · simp [RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
      have := ih fun u hu => hL u (List.mem_cons_of_mem _ hu)
      simp only [List.map_cons, List.sum_cons, hdd] at this ⊢
      omega
  have hs := hsum r.trees (Record.TreesNormal.mem hN)
  have hcj : (r.vertexTrees[j]).2.crossings ≤ 2 * (r.vertexTrees[j]).2.leaves := by
    rcases Record.TreesNormal.mem hN _ (by
        simp only [Record.trees, List.mem_append, List.mem_map]; exact .inl ⟨_, List.getElem_mem hj, rfl⟩) with hn | h0
    · have := hn.crossings_le; omega
    · rw [h0]; simp [RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
  have hck : (r.vertexTrees[k]).2.crossings ≤ 2 * (r.vertexTrees[k]).2.leaves := by
    rcases Record.TreesNormal.mem hN _ (by
        simp only [Record.trees, List.mem_append, List.mem_map]; exact .inl ⟨_, List.getElem_mem hk, rfl⟩) with hn | h0
    · have := hn.crossings_le; omega
    · rw [h0]; simp [RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
  have hdj : dd (r.vertexTrees[j]).2 = 2 * (r.vertexTrees[j]).2.leaves - (r.vertexTrees[j]).2.crossings := rfl
  have hdk : dd (r.vertexTrees[k]).2 = 2 * (r.vertexTrees[k]).2.leaves - (r.vertexTrees[k]).2.crossings := rfl
  unfold Record.treeLeaves Record.treeCrossings
  constructor <;> omega

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **The clearing at `x` keeps the tree found at a dart `y` of another vertex**, at another place than that of
`x`. -/
theorem hubTree_clearVertex_other {Kt : OpenKit} {K : RecordKit} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {S : OState Dt} (hD : DenotesE Kt K r nm e S)
    {x y : Dt} (hxy : ¬ S.S.left.SameCycle x y) (hsx : ClearSpot r (e x).val)
    (hy : r.hubIndex (e y).val < r.vertexTrees.length) :
    r.hubIndex (e y).val ≠ r.hubIndex (e x).val ∧
      (r.clearVertex (e x).val).hubTree (e y).val = r.hubTree (e y).val := by
  have hxi := hsx.hub_lt
  have hne : r.hubIndex (e y).val ≠ r.hubIndex (e x).val := by
    intro heq
    obtain ⟨u, -, hu₂⟩ := hub_sameCycle hD hxi
    have hux : S.S.left.SameCycle u x := (hu₂ x).mp (List.findIdx_getElem (w := hxi))
    have huy : S.S.left.SameCycle u y := by
      refine (hu₂ y).mp ?_
      have := List.findIdx_getElem (w := hy)
      simp only [Record.hubIndex] at heq
      simp only [Record.hubIndex, heq] at this ⊢
      exact this
    exact hxy (hux.symm.trans huy)
  refine ⟨hne, ?_⟩
  have hidx := hubIndex_clearVertex hD x y
  obtain ⟨ρ', ch, gp, ws, hd⟩ : ∃ ρ' ch gp ws, r.clearData (e x).val = some (ρ', ch, gp, ws) :=
    ⟨_, _, _, _, Record.clearData_eq hxi⟩
  obtain ⟨hvt, -⟩ := Record.clearVertex_some hd
  have hy' : (r.clearVertex (e x).val).hubIndex (e y).val < (r.clearVertex (e x).val).vertexTrees.length := by
    rw [hidx, hvt, List.length_set]; exact hy
  unfold Record.hubTree
  rw [Record.hubRec_eq hy', Record.hubRec_eq hy]
  have key : ∀ (L : List (ℕ × RTree)) (k : ℕ) (hk : k < L.length),
      L = r.vertexTrees.set (r.hubIndex (e x).val) ((e x).val,
        RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)) →
      k = r.hubIndex (e y).val → (L[k]'hk).2 = (r.vertexTrees[r.hubIndex (e y).val]'hy).2 := by
    intro L k hk hL hk'
    subst hL hk'
    rw [List.getElem_set_ne (Ne.symm hne)]
  exact key _ _ hy' hvt hidx

end SymPlGH.Paper.Section14Record
