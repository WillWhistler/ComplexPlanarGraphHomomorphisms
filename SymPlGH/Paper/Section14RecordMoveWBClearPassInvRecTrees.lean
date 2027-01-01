module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvTrees

/-!
# The trees of the record after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The trees after the pass are the vertex trees with the crossing of the pass (`Record.passTree`) and the hanging trees
before it, in another order (`passRec_trees_perm`). Hence the keys of the trees are those before, with the key of a
new crossing (`passRec_keys_perm`), and likewise the keys of the crossings and of the readout leaves; the items of
the trees in contour order are those before, the sides of the crossing of the pass reading its new node, with the
two sides of a new crossing (`passRec_ritems_perm`); the leaves, the corner and readout leaves and the vertex trees
are kept, and the crossings grow by one for a new crossing (`passRec_counts`). The trees refer to the program after
the pass, their readout leaves fit (`passRec_treesBelow`, `passRec_fit`), and every vertex tree keeps a leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-! ## The crossing of the pass on a list of trees -/

/-- The number of corner leaves named `cn` in a list of trees. -/
def cornerCount (cn : ℕ) (ts : List RTree) : ℕ := (ts.flatMap RTree.cornerNames).count cn

theorem passTree_true (hf : r.passFresh k = true) (t : RTree) :
    r.passTree k t = RTree.substCorner (r.passCn k) (passX (r.passCn k) (r.passKey k) (r.passNode k)) t := by
  simp [Record.passTree, hf]

theorem passTree_false (hf : r.passFresh k = false) (t : RTree) :
    r.passTree k t = t.setNode (r.passKey k) (r.passNode k) := by
  simp [Record.passTree, hf]

theorem passTree_keys (ts : List RTree) :
    ((ts.map (r.passTree k)).flatMap RTree.keys).Perm (ts.flatMap RTree.keys ++
      if r.passFresh k then List.replicate (cornerCount (r.passCn k) ts) (r.passKey k) else []) := by
  induction ts with
  | nil => cases r.passFresh k <;> simp [cornerCount]
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, cornerCount, List.count_append] at ih ⊢
    cases hf : r.passFresh k
    · rw [hf] at ih
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at ih ⊢
      rw [passTree_false hf, RTree.setNode_keys]
      exact ih.append_left _
    · rw [hf] at ih
      simp only [↓reduceIte] at ih ⊢
      rw [passTree_true hf]
      refine ((RTree.substCorner_keys _ _ _ t).append ih).trans ?_
      rw [List.replicate_add]
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

theorem passTree_crossingKeys (ts : List RTree) :
    ((ts.map (r.passTree k)).flatMap RTree.crossingKeys).Perm (ts.flatMap RTree.crossingKeys ++
      if r.passFresh k then List.replicate (cornerCount (r.passCn k) ts) (r.passKey k) else []) := by
  induction ts with
  | nil => cases r.passFresh k <;> simp [cornerCount]
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, cornerCount, List.count_append] at ih ⊢
    cases hf : r.passFresh k
    · rw [hf] at ih
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at ih ⊢
      rw [passTree_false hf, RTree.setNode_crossingKeys]
      exact ih.append_left _
    · rw [hf] at ih
      simp only [↓reduceIte] at ih ⊢
      rw [passTree_true hf]
      refine ((RTree.substCorner_crossingKeys _ _ _ t).append ih).trans ?_
      rw [List.replicate_add]
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

theorem passTree_ritems (ts : List RTree) :
    ((ts.map (r.passTree k)).flatMap RTree.ritems).Perm (if r.passFresh k then ts.flatMap RTree.ritems ++
      (List.replicate (cornerCount (r.passCn k) ts)
        [⟨r.passKey k, some false, r.passNode k⟩, ⟨r.passKey k, some true, r.passNode k⟩]).flatten
      else (ts.flatMap RTree.ritems).map (passRel (r.passKey k) (r.passNode k))) := by
  induction ts with
  | nil => cases r.passFresh k <;> simp [cornerCount]
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, cornerCount, List.count_append] at ih ⊢
    cases hf : r.passFresh k
    · rw [hf] at ih
      simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [passTree_false hf, RTree.setNode_ritems, List.map_append]
      exact ih.append_left _
    · rw [hf] at ih
      simp only [↓reduceIte] at ih ⊢
      rw [passTree_true hf]
      refine ((RTree.substCorner_ritems _ _ _ t).append ih).trans ?_
      rw [List.replicate_add, List.flatten_append]
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

theorem passTree_readoutKeys (t : RTree) : (r.passTree k t).readoutKeys = t.readoutKeys := by
  unfold Record.passTree; split
  · exact RTree.substCorner_readoutKeys _ _ _ t
  · exact RTree.setNode_readoutKeys _ _ t

theorem passTree_leaves (t : RTree) : (r.passTree k t).leaves = t.leaves := by
  unfold Record.passTree; split
  · exact RTree.substCorner_leaves _ _ _ t
  · exact RTree.setNode_leaves _ _ t

theorem passTree_corners (t : RTree) : (r.passTree k t).corners = t.corners := by
  unfold Record.passTree; split
  · exact RTree.substCorner_corners _ _ _ t
  · exact RTree.setNode_corners _ _ t

theorem passTree_cornerNames (t : RTree) : (r.passTree k t).cornerNames = t.cornerNames := by
  unfold Record.passTree; split
  · exact RTree.substCorner_cornerNames _ _ _ t
  · exact RTree.setNode_cornerNames _ _ t

theorem passTree_nodesBelow {b : ℕ} (hb : r.passNode k < b) (t : RTree) (ht : t.NodesBelow b) :
    (r.passTree k t).NodesBelow b := by
  unfold Record.passTree; split
  · exact RTree.substCorner_nodesBelow _ _ _ hb t ht
  · exact RTree.setNode_nodesBelow _ hb t ht

theorem passTree_fit {ws : WordProgram} (t : RTree) (ht : t.ReadoutsFit ws) : (r.passTree k t).ReadoutsFit ws := by
  unfold Record.passTree; split
  · exact RTree.substCorner_fit _ _ _ t ht
  · exact RTree.setNode_fit _ _ t ht

mutual
theorem RTree.crossingKeys_sub_keys : ∀ (t : RTree) (κ : ℕ), κ ∈ t.crossingKeys → κ ∈ t.keys
  | .equality cs, κ, h => RForest.crossingKeys_sub_keys cs κ h
  | .crossing key _ _ c, κ, h => by
    simp only [RTree.crossingKeys, List.mem_cons] at h
    simp only [RTree.keys, List.mem_cons]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (RTree.crossingKeys_sub_keys c κ h)
  | .readout _ _ _ _, κ, h => by simp [RTree.crossingKeys] at h
  | .corner _, κ, h => by simp [RTree.crossingKeys] at h
theorem RForest.crossingKeys_sub_keys : ∀ (cs : RForest) (κ : ℕ), κ ∈ cs.crossingKeys → κ ∈ cs.keys
  | .nil, κ, h => by simp [RForest.crossingKeys] at h
  | .cons t rest, κ, h => by
    simp only [RForest.crossingKeys, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact Or.inl (RTree.crossingKeys_sub_keys t κ h)
    · exact Or.inr (RForest.crossingKeys_sub_keys rest κ h)
end

mutual
/-- The items of a tree name its keys. -/
theorem RTree.key_mem_ritems : ∀ (t : RTree), ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, h => RForest.key_mem_ritems cs it h
  | .crossing key p _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.key_mem_ritems c it h]
    · simp [RTree.keys]
  | .readout key _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h
/-- The items of a forest name its keys. -/
theorem RForest.key_mem_ritems : ∀ (cs : RForest), ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.key_mem_ritems t it h]
    · simp [RForest.keys, RForest.key_mem_ritems rest it h]
end

/-! ## The trees of the record -/

variable (hS : StageInv K letters r) (hs : PassSpot r k)

/-- The stretch trees of a record. -/
def Record.stretchTrees (r : Record) : List RTree := r.stretches.flatMap fun s => s.2.map Prod.snd

theorem Record.trees_split (r : Record) : r.trees = r.vertexTrees.map Prod.snd ++ r.stretchTrees := rfl

include hS hs in
/-- **The trees after the pass**: the vertex trees with the crossing of the pass, and the hanging trees before it. -/
theorem passRec_trees_perm : (r.passRec k).trees.Perm
    ((r.vertexTrees.map Prod.snd).map (r.passTree k) ++ r.stretchTrees) := by
  have h := hs.fz_ne
  have e0 : (r.vertexTrees.map fun v => (v.1, r.passTree k v.2)).map Prod.snd =
      (r.vertexTrees.map Prod.snd).map (r.passTree k) := by simp [List.map_map, Function.comp_def]
  rw [Record.trees_split, Record.stretchTrees, Record.stretchTrees, passRec_vertexTrees h, passRec_stretches h, e0]
  refine List.Perm.append_left _ ?_
  have hRk := (hs.R_inv k hs.k_lt).1
  have hp := moveStretch_perm r.stretches (r.graph.L k) (r.graph.R k) hS.stretchesKeyed.1 (Ne.symm hs.Rk_ne)
  have e : ∀ ss : List (ℕ × List (Bool × RTree)), (ss.flatMap fun s => s.2.map Prod.snd) =
      (ss.flatMap fun s => s.2).map Prod.snd := by
    intro ss; simp [List.map_flatMap]
  rw [e, e]
  exact hp.map _

include hS in
/-- The keys of a new crossing are fresh. -/
theorem passKey_fresh (hf : r.passFound k = none) (hs : PassSpot r k) : ∀ t ∈ r.trees, r.passKey k ∉ t.keys := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hk⟩ := passWs_facts hS hs
  intro t ht hκ
  have := lt_keyBound_of_tree r ht hκ
  rw [hk hf] at this
  omega

include hS hs in
/-- The vertex trees have one corner leaf of `k` when a crossing is new. -/
theorem passCount_fresh (hf : r.passFresh k = true) : cornerCount (r.passCn k) (r.vertexTrees.map Prod.snd) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
  rw [hfr] at hf
  exact hs.corner_once (Option.isNone_iff_eq_none.mp hf)

include hS hs in
/-- **The keys of the trees after the pass**: those before, and the key of a new crossing. -/
theorem passRec_keys_perm : ((r.passRec k).trees.flatMap RTree.keys).Perm
    (r.trees.flatMap RTree.keys ++ if r.passFresh k then [r.passKey k] else []) := by
  refine ((passRec_trees_perm hS hs).flatMap_right _).trans ?_
  rw [List.flatMap_append, Record.trees_split, List.flatMap_append]
  refine ((passTree_keys _).append_right _).trans ?_
  split
  · next hf =>
    rw [passCount_fresh hS hs hf]
    simp only [List.replicate_one, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · simp

include hS hs in
/-- **The keys of the crossings after the pass**: those before, and the key of a new crossing. -/
theorem passRec_crossingKeys_perm : ((r.passRec k).trees.flatMap RTree.crossingKeys).Perm
    (r.trees.flatMap RTree.crossingKeys ++ if r.passFresh k then [r.passKey k] else []) := by
  refine ((passRec_trees_perm hS hs).flatMap_right _).trans ?_
  rw [List.flatMap_append, Record.trees_split, List.flatMap_append]
  refine ((passTree_crossingKeys _).append_right _).trans ?_
  split
  · next hf =>
    rw [passCount_fresh hS hs hf]
    simp only [List.replicate_one, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · simp

include hS hs in
/-- **The keys of the readout leaves after the pass** are those before. -/
theorem passRec_readoutKeys_perm : ((r.passRec k).trees.flatMap RTree.readoutKeys).Perm
    (r.trees.flatMap RTree.readoutKeys) := by
  refine ((passRec_trees_perm hS hs).flatMap_right _).trans ?_
  rw [List.flatMap_append, Record.trees_split, List.flatMap_append, List.flatMap_map]
  simp only [passTree_readoutKeys]
  exact List.Perm.refl _

include hS hs in
/-- The key of the crossing of the pass is a key of no hanging tree, and of a vertex tree only for an old crossing. -/
theorem passKey_not_stretch : ∀ t ∈ r.stretchTrees, r.passKey k ∉ t.keys := by
  intro t ht hκ
  obtain ⟨-, -, -, -, -, -, -, hfr, hk, hk'⟩ := passWs_facts hS hs
  cases hf : r.passFound k with
  | none =>
    have := lt_keyBound_of_tree r (by rw [Record.trees_split]; exact List.mem_append_right _ ht) hκ
    rw [hk' hf] at this; omega
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    obtain ⟨v, hv, -, hκv, -⟩ := passFound_spec hS hf
    rw [hk κ p inv hf] at hκ
    have hnd : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
    rw [Record.trees_split, List.flatMap_append, List.nodup_append] at hnd
    have hvk : κ ∈ (r.vertexTrees.map Prod.snd).flatMap RTree.keys :=
      List.mem_flatMap.mpr ⟨v.2, List.mem_map_of_mem hv, RTree.crossingKeys_sub_keys v.2 κ hκv⟩
    exact hnd.2.2 κ hvk κ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩) rfl

include hS hs in
/-- **The items of the trees after the pass**: those before with the sides of the crossing of the pass reading its
new node, and the two sides of a new crossing. -/
theorem passRec_ritems_perm : ((r.passRec k).trees.flatMap RTree.ritems).Perm
    ((r.trees.flatMap RTree.ritems).map (passRel (r.passKey k) (r.passNode k)) ++
      if r.passFresh k then [⟨r.passKey k, some false, r.passNode k⟩, ⟨r.passKey k, some true, r.passNode k⟩]
      else []) := by
  refine ((passRec_trees_perm hS hs).flatMap_right _).trans ?_
  rw [List.flatMap_append, Record.trees_split, List.flatMap_append, List.map_append]
  have hst : (r.stretchTrees.flatMap RTree.ritems).map (passRel (r.passKey k) (r.passNode k)) =
      r.stretchTrees.flatMap RTree.ritems := by
    refine (List.map_congr_left (g := fun x => x) fun it hit => ?_).trans (List.map_id' _)
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
    exact passRel_of_key_ne fun e => passKey_not_stretch hS hs t ht (e ▸ RTree.key_mem_ritems t it hit)
  rw [hst]
  refine ((passTree_ritems _).append_right _).trans ?_
  split
  · next hf =>
    rw [passCount_fresh hS hs hf]
    have hfr := hf
    obtain ⟨-, -, -, -, -, -, -, hfr', -, hk'⟩ := passWs_facts hS hs
    rw [hfr'] at hfr
    have hnone := Option.isNone_iff_eq_none.mp hfr
    have hv : ((r.vertexTrees.map Prod.snd).flatMap RTree.ritems).map (passRel (r.passKey k) (r.passNode k)) =
        (r.vertexTrees.map Prod.snd).flatMap RTree.ritems := by
      refine (List.map_congr_left (g := fun x => x) fun it hit => ?_).trans (List.map_id' _)
      obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
      refine passRel_of_key_ne fun e => passKey_fresh hS hnone hs t ?_ (e ▸ RTree.key_mem_ritems t it hit)
      rw [Record.trees_split]; exact List.mem_append_left _ ht
    rw [hv]
    simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · simp

include hS hs in
/-- **The counts of the trees after the pass**: the same leaves, corner and readout leaves and vertex trees, and one
crossing more for a new crossing. -/
theorem passRec_counts : (r.passRec k).treeLeaves = r.treeLeaves ∧ (r.passRec k).treeCorners = r.treeCorners ∧
    (r.passRec k).treeReadouts = r.treeReadouts ∧
    (r.passRec k).treeCrossings = r.treeCrossings + (if r.passFresh k then 1 else 0) ∧
    (r.passRec k).vertexTrees.length = r.vertexTrees.length := by
  have hP := passRec_trees_perm hS hs
  have sumP : ∀ f : RTree → ℕ, ((r.passRec k).trees.map f).sum =
      (((r.vertexTrees.map Prod.snd).map (r.passTree k)).map f).sum + (r.stretchTrees.map f).sum := by
    intro f; rw [(hP.map f).sum_eq, List.map_append, List.sum_append]
  have sumR : ∀ f : RTree → ℕ, (r.trees.map f).sum = ((r.vertexTrees.map Prod.snd).map f).sum +
      (r.stretchTrees.map f).sum := by
    intro f; rw [Record.trees_split, List.map_append, List.sum_append]
  refine ⟨?_, ?_, ?_, ?_, by rw [passRec_vertexTrees hs.fz_ne, List.length_map]⟩
  · unfold Record.treeLeaves; rw [sumP, sumR, List.map_map]; simp only [Function.comp_def, passTree_leaves]
  · unfold Record.treeCorners; rw [sumP, sumR, List.map_map]; simp only [Function.comp_def, passTree_corners]
  · have hro : ∀ t, (r.passTree k t).readouts = t.readouts := fun t => by
      simp only [RTree.readouts, passTree_readoutKeys]
    unfold Record.treeReadouts; rw [sumP, sumR, List.map_map]; simp only [Function.comp_def, hro]
  · have hc := (passRec_crossingKeys_perm hS hs).length_eq
    have e : ∀ r₀ : Record, r₀.treeCrossings = (r₀.trees.flatMap RTree.crossingKeys).length := by
      intro r₀; simp only [Record.treeCrossings, List.length_flatMap]; rfl
    rw [e, e, hc, List.length_append]
    split <;> simp

include hS hs in
/-- **The trees after the pass refer to the program after it.** -/
theorem passRec_treesBelow : ∀ t ∈ (r.passRec k).trees, t.NodesBelow (r.passRec k).program.length := by
  obtain ⟨⟨more, hm⟩, -, hn, -⟩ := passWs_facts hS hs
  have hle : r.program.length ≤ (r.passWs k).length := by rw [hm, List.length_append]; omega
  rw [passRec_program hs.fz_ne]
  intro t ht
  rcases List.mem_append.mp ((passRec_trees_perm hS hs).mem_iff.mp ht) with ht | ht
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact passTree_nodesBelow hn u (RTree.nodesBelow_le hle _ (hS.treesBelow u (by
      rw [Record.trees_split]; exact List.mem_append_left _ hu)))
  · exact RTree.nodesBelow_le hle _ (hS.treesBelow t (by rw [Record.trees_split]; exact List.mem_append_right _ ht))

include hS hs in
/-- **The readout leaves of the trees after the pass fit their strings.** -/
theorem passRec_fit : ∀ t ∈ (r.passRec k).trees, t.ReadoutsFit (r.passRec k).program := by
  obtain ⟨⟨more, hm⟩, -⟩ := passWs_facts hS hs
  rw [passRec_program hs.fz_ne, hm]
  have hold : ∀ t ∈ r.trees, t.ReadoutsFit (r.program ++ more) := fun t ht =>
    RTree.readoutsFit_of_append _ _ hS.backward _ (hS.treesBelow t ht) (hS.fit t ht)
  intro t ht
  rcases List.mem_append.mp ((passRec_trees_perm hS hs).mem_iff.mp ht) with ht | ht
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact passTree_fit u (hold u (by rw [Record.trees_split]; exact List.mem_append_left _ hu))
  · exact hold t (by rw [Record.trees_split]; exact List.mem_append_right _ ht)

theorem passTree_nil : r.passTree k (.equality .nil) = .equality .nil := by
  unfold Record.passTree; split <;> rfl

include hs in
/-- **Every vertex tree after the pass has a leaf, or is a leg that ends nowhere.** -/
theorem passRec_vertexLeaves (hv : ∀ v ∈ r.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil) :
    ∀ v ∈ (r.passRec k).vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil := by
  rw [passRec_vertexTrees hs.fz_ne]
  intro v hv'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
  rcases hv w hw with h | h
  · left; rw [passTree_leaves]; exact h
  · right; show r.passTree k w.2 = _; rw [h, passTree_nil]

include hs in
/-- The roots of the vertex trees are kept. -/
theorem passRec_roots : (r.passRec k).vertexTrees.map Prod.fst = r.vertexTrees.map Prod.fst := by
  rw [passRec_vertexTrees hs.fz_ne, List.map_map]; rfl

end SymPlGH.Paper.Section14Record
