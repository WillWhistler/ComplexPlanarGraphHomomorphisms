module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvTrees

/-!
# The keys, the stretches and the darts of the faces after the move at an unshaded doubled leaf

Proof of Lemma 14.23, the move of Lemma 14.11 on records (`wlpStep`). The trees after the move are the new tree of
the hub, the trees of the other vertices, and the hanging trees: those of the stretches on the surviving edges, with
the stretches of the two edges of the leaf and the tree of the leaf; every one of them except the new tree of the hub
is a different tree of the record (`wlpStep_rtrees_subperm`). The new tree of the hub has the further legs of the old
one and the fresh key of the readout leaf, so the keys stay distinct (`wlpStep_keysNodup`). The stretches are keyed
by the ranks of the surviving darts (`wlpStep_stretchesKeyed`), and the faces other than the bigon keep their darts,
renumbered (`wlpStep_facesNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

theorem lt_freshKey_of_tree (r : Record) {κ : ℕ} (h : κ ∈ r.trees.flatMap RTree.keys) : κ < r.freshKey := by
  unfold Record.freshKey
  have := le_foldr_max_of_mem (List.mem_append_left (r.allItems.map RItem.key) h)
  omega

/-- The trees of the vertices after the move: the new tree of the hub, then those of the vertices other than the
leaf and the hub. -/
theorem leafVertexTrees_snd (r : Record) (d : ℕ) (hub : RTree) :
    (r.leafVertexTrees d hub).map Prod.snd =
      hub :: (r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd := by
  simp only [Record.leafVertexTrees, List.map_cons, List.map_map]
  congr 1
  have e : (r.vertexTrees.filter fun v => !(decide (v.1 = d) || decide (v.1 = r.graph.leafR₂ d))) =
      r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d]) :=
    List.filter_congr fun v _ => by
      by_cases h₁ : v.1 = d <;> by_cases h₂ : v.1 = r.graph.leafR₂ d <;> simp [h₁, h₂]
  rw [e]; rfl

/-- The surviving darts with a shaded face, which key the stretches after the move. -/
abbrev DartCode.leafKept (c : DartCode) (d : ℕ) : List ℕ :=
  (List.range c.count).filter fun i => c.leafKeep d i && c.shadedAt i

theorem DartCode.mem_leafKept {c : DartCode} {d i : ℕ} :
    i ∈ c.leafKept d ↔ i < c.count ∧ c.leafKeep d i = true ∧ c.shadedAt i = true := by
  simp [DartCode.leafKept]

/-- The hanging trees after the move. -/
theorem leafStretches_trees (r : Record) (d : ℕ) :
    (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd) =
      ((r.graph.leafKept d).flatMap fun i => if i = r.graph.R (r.graph.leafKi d) then
        r.stretchAt i ++ r.leafInterval d else r.stretchAt i).map Prod.snd := by
  rw [Record.leafStretches, List.flatMap_map, List.map_flatMap]

theorem leafKeep_R (c : DartCode) (d : ℕ) : c.leafKeep d (c.R d) = false := by
  simp [DartCode.leafKeep, DartCode.leafGone]

theorem leafKeep_L (c : DartCode) (d : ℕ) : c.leafKeep d (c.L d) = false := by
  simp [DartCode.leafKeep, DartCode.leafGone]

/-- **The hanging trees after the move** are, up to order, the entries of the stretches at the surviving darts and
at the two edges of the leaf, and the tree of the leaf, when the stretch on the edge before `P_z` survives. -/
theorem leafStretches_perm (r : Record) (d : ℕ) (hk : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true)
    (hsh : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true)
    (hlt : r.graph.R (r.graph.leafKi d) < r.graph.count) :
    ((r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)).Perm
      ((((r.graph.leafKept d ++ [r.graph.R d, r.graph.L d]).filterMap fun k => r.stretches.lookup k).flatten.map
        Prod.snd) ++ [r.vertexTreeAt d]) := by
  rw [leafStretches_trees]
  have hnd : (r.graph.leafKept d).Nodup := List.nodup_range.filter _
  have p₁ := flatMap_ite_perm (r.graph.leafKept d) hnd (r.graph.R (r.graph.leafKi d)) r.stretchAt (r.leafInterval d)
  have hmem : r.graph.R (r.graph.leafKi d) ∈ r.graph.leafKept d := by
    exact DartCode.mem_leafKept.mpr ⟨hlt, hk, hsh⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)] at p₁
  have e : (r.graph.leafKept d ++ [r.graph.R d, r.graph.L d]).flatMap r.stretchAt =
      ((r.graph.leafKept d ++ [r.graph.R d, r.graph.L d]).filterMap fun k => r.stretches.lookup k).flatten :=
    flatMap_lookup_getD _ _
  have p₂ : ((r.graph.leafKept d).flatMap r.stretchAt ++ r.leafInterval d).Perm
      ((r.graph.leafKept d ++ [r.graph.R d, r.graph.L d]).flatMap r.stretchAt ++
        [(r.graph.shore.getD d false, r.vertexTreeAt d)]) := by
    rw [List.flatMap_append, Record.leafInterval]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
    exact (List.perm_append_singleton _ _).symm
  rw [← e]
  have := (p₁.trans p₂).map Prod.snd
  simpa using this

/-- The corner `P_z` is a dart. -/
theorem DartCode.leafKi_lt {c : DartCode} (hc : c.FromMap) {d : ℕ} (hd : d < c.count) : c.leafKi d < c.count := by
  unfold DartCode.leafKi DartCode.Linv
  cases hf : (List.range c.count).find? (fun j => decide (c.L j = c.R d)) with
  | none => exact hc.R_lt d hd
  | some j => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

/-- The trees after the move: the new tree of the hub, the trees of the other vertices, the hanging trees. -/
theorem wlpStep_rtrees (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    r'.rtrees = hubAfter (r.leafReadout lk d) th ::
      ((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
        (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)) := by
  obtain ⟨U', cz', th', hs', -, hv, hst, -⟩ := wlpStep_parts h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨-, -, rfl⟩ := hs'
  show r'.vertexTrees.map Prod.snd ++ r'.stretches.flatMap (fun s => s.2.map Prod.snd) = _
  rw [hv, hst, leafVertexTrees_snd, List.cons_append]

theorem lookup_eq_vertexTreeAt {j : ℕ} (hj : (r.vertexTrees.lookup j).isSome) :
    r.vertexTrees.lookup j = some (r.vertexTreeAt j) := by
  unfold Record.vertexTreeAt
  cases hl : r.vertexTrees.lookup j with
  | none => simp [hl] at hj
  | some t => rfl

/-- **The trees of the record**, up to order: the tree of the hub, then the trees that the move keeps (with the tree
of the leaf and the hanging trees of its edges among them, `wlpStep_rtrees`), when the vertices have distinct root
darts, the leaf has a tree, no stretch is keyed by a dart of the leaf or by `P_x`, and the stretch on the edge before
`P_z` survives. -/
theorem wlpStep_rtrees_perm (hI : StageInv K letters r) (_h : wlpStep ops lk r d = some r') (hc : r.graph.FromMap)
    (hd : d < r.graph.count) (hl : r.graph.L d ≠ d) (hvk : (r.vertexTrees.map Prod.fst).Nodup)
    (hleaf : (d, r.vertexTreeAt d) ∈ r.vertexTrees)
    (hns : ∀ s ∈ r.stretches, s.1 ≠ d ∧ s.1 ≠ r.graph.leafR₂ d)
    (hk : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true)
    (hsh : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    r.rtrees.Perm (r.vertexTreeAt (r.graph.leafR₂ d) ::
      ((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
        (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd))) := by
  have hdist := hc.leaf_distinct hd hl
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨-, -, hdR₂⟩, ⟨hLR, -⟩, -⟩ := hdist
  set Fv := (r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd
  set ks := r.graph.leafKept d ++ [r.graph.R d, r.graph.L d]
  have hks : ks.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range.filter _, by simp [Ne.symm hLR], ?_⟩
    intro a ha b hb e
    subst e
    have := (DartCode.mem_leafKept.mp ha).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · rw [leafKeep_R] at this; cases this
    · rw [leafKeep_L] at this; cases this
  -- the vertices
  have h₁ : r.vertexTrees.lookup (r.graph.leafR₂ d) = some (r.vertexTreeAt (r.graph.leafR₂ d)) :=
    lookup_eq_vertexTreeAt (lookup_isSome_of_mem (hub_mem_trees hs))
  have h₂ : r.vertexTrees.lookup d = some (r.vertexTreeAt d) := lookup_eq_vertexTreeAt (lookup_isSome_of_mem hleaf)
  have pv := perm_lookups_filter r.vertexTrees hvk [r.graph.leafR₂ d, d] (by
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun e => hdR₂ e.symm)
  simp only [List.filterMap_cons, h₁, h₂, List.filterMap_nil] at pv
  -- the stretches
  have hall : ∀ s ∈ r.stretches, s.1 ∈ ks := by
    intro s hs'
    have hlt := hI.stretchesKeyed.2 s hs'
    obtain ⟨n₁, n₂⟩ := hns s hs'
    by_cases hkeep : r.graph.leafKeep d s.1 = true
    · exact List.mem_append_left _ (DartCode.mem_leafKept.mpr ⟨hlt, hkeep, hI.stretchesShaded s hs'⟩)
    · refine List.mem_append_right _ ?_
      have hg : r.graph.leafGone d s.1 = true := by simpa [DartCode.leafKeep] using hkeep
      simp only [DartCode.leafGone, Bool.or_eq_true, decide_eq_true_eq] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hg with ((h' | h') | h') | h'
      · exact absurd h' n₁
      · exact Or.inr h'
      · exact Or.inl h'
      · exact absurd h' n₂
  have pst := perm_lookups r.stretches hI.stretchesKeyed.1 ks hks hall
  have pst' : (r.stretches.flatMap fun s => s.2.map Prod.snd).Perm
      ((ks.filterMap fun k => r.stretches.lookup k).flatten.map Prod.snd) := by
    have e₁ : r.stretches.flatMap (fun s => s.2.map Prod.snd) =
        (r.stretches.map Prod.snd).flatMap fun l => l.map Prod.snd := by
      rw [List.flatMap_map]
    have e₂ : (ks.filterMap fun k => r.stretches.lookup k).flatten.map Prod.snd =
        (ks.filterMap fun k => r.stretches.lookup k).flatMap fun l => l.map Prod.snd := by
      simp [List.map_flatten, List.flatMap]
    rw [e₁, e₂]
    exact (pst.flatMap_right _).symm
  have pl := leafStretches_perm r d hk hsh (hc.R_lt _ (DartCode.leafKi_lt hc hd))
  show (r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).Perm _
  refine (pv.symm.append pst').trans ?_
  have e : ([r.vertexTreeAt (r.graph.leafR₂ d), r.vertexTreeAt d] ++ Fv) ++
      (ks.filterMap fun k => r.stretches.lookup k).flatten.map Prod.snd =
      r.vertexTreeAt (r.graph.leafR₂ d) :: (r.vertexTreeAt d :: (Fv ++
        (ks.filterMap fun k => r.stretches.lookup k).flatten.map Prod.snd)) := by simp
  rw [e]
  refine List.Perm.cons _ ?_
  refine (List.perm_append_singleton _ _).symm.trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left _ pl.symm

/-- **The keys of the trees after the move are distinct.** -/
theorem wlpStep_keysNodup (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hc : r.graph.FromMap)
    (hd : d < r.graph.count) (hl : r.graph.L d ≠ d) (hvk : (r.vertexTrees.map Prod.fst).Nodup)
    (hleaf : (d, r.vertexTreeAt d) ∈ r.vertexTrees)
    (hns : ∀ s ∈ r.stretches, s.1 ≠ d ∧ s.1 ≠ r.graph.leafR₂ d)
    (hk : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true)
    (hsh : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true) : (r'.rtrees.flatMap RTree.keys).Nodup := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hX := (leafHub_rest hs).1
  have hp := wlpStep_rtrees_perm hI h hc hd hl hvk hleaf hns hk hsh hs
  set rest := (r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
    (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)
  have hold := (hp.flatMap_right RTree.keys).nodup_iff.mp hI.keysNodup
  rw [List.flatMap_cons, hX] at hold
  rw [wlpStep_rtrees h hs, List.flatMap_cons, hubAfter_keys]
  have hrest : (th.keys ++ rest.flatMap RTree.keys).Nodup :=
    (List.nodup_append.mp (by simpa [List.append_assoc] using hold)).2.1
  rw [List.append_assoc, List.nodup_append]
  refine ⟨?_, hrest, ?_⟩
  · simp only [Record.leafReadout]; split <;> simp
  · intro a ha b hb e
    subst e
    simp only [Record.leafReadout] at ha
    split at ha
    · rename_i key k p hx
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hx
      obtain ⟨y, -, rfl, -, -⟩ := hx
      simp only [List.mem_singleton] at ha
      subst ha
      have hmem : r.freshKey ∈ r.rtrees.flatMap RTree.keys := by
        refine (hp.flatMap_right RTree.keys).symm.subset ?_
        rw [List.flatMap_cons, hX]
        simp only [List.mem_append] at hb ⊢
        tauto
      exact absurd (lt_freshKey_of_tree r hmem) (lt_irrefl _)
    · simp at ha

/-! ## The stretches and the darts of the faces -/

theorem leafRank_nodup (c : DartCode) (d : ℕ) {l : List ℕ} (hl : l.Nodup) (hk : ∀ i ∈ l, c.leafKeep d i = true) :
    (l.map (c.leafRank d)).Nodup :=
  hl.map_on fun x hx y hy hxy => rankBelow_injective _ (hk x hx) (hk y hy) hxy

theorem leafGraph_count_eq (c : DartCode) (d : ℕ) :
    (c.leafGraph d).count = ((List.range c.count).filter (c.leafKeep d)).length := rfl

/-- **The stretches after the move are keyed by distinct darts in range.** -/
theorem wlpStep_stretchesKeyed (h : wlpStep ops lk r d = some r') :
    (r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count := by
  obtain ⟨U, cz, th, -, hg, -, hst, -⟩ := wlpStep_parts h
  rw [hst, hg, leafGraph_count_eq]
  refine ⟨?_, ?_⟩
  · rw [Record.leafStretches, List.map_map]
    exact leafRank_nodup _ _ (List.nodup_range.filter _) fun i hi =>
      (DartCode.mem_leafKept.mp hi).2.1
  · intro s hs
    simp only [Record.leafStretches, List.mem_map] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    obtain ⟨hi₁, hi₂, -⟩ := DartCode.mem_leafKept.mp hi
    exact rankBelow_lt _ hi₁ hi₂

/-- The faces after the move: every face is a face of the record without `d`, its darts renumbered and as many
entries. -/
theorem wlpStep_mem_faces (h : wlpStep ops lk r d = some r') :
    ∀ f ∈ r'.faces, ∃ f₀ ∈ r.faces, d ∉ f₀.1 ∧ f.1 = f₀.1.map (r.graph.leafRank d) ∧
      f.2.1.length = f₀.2.1.length ∧ (r.graph.leafKi d ∉ f₀.1 → f = (f₀.1.map (r.graph.leafRank d), f₀.2.1, f₀.2.2)) := by
  obtain ⟨U, cz, th, -, -, -, -, -, -, -, E, c, hf, hE⟩ := wlpStep_parts h
  intro f hfm
  rw [hf, List.mem_filterMap] at hfm
  obtain ⟨f₀, hf₀, e⟩ := hfm
  refine ⟨f₀, hf₀, ?_⟩
  by_cases hd : d ∈ f₀.1
  · simp [hd] at e
  · by_cases hk : r.graph.leafKi d ∈ f₀.1
    · simp only [hd, hk, ite_false, ite_true, Option.some.injEq] at e
      subst e
      exact ⟨hd, rfl, hE f₀, fun h' => absurd hk h'⟩
    · simp only [hd, hk, ite_false, Option.some.injEq] at e
      subst e
      exact ⟨hd, rfl, rfl, fun _ => rfl⟩

/-- The darts of the faces after the move. -/
theorem wlpStep_faces_darts (h : wlpStep ops lk r d = some r') :
    r'.faces.flatMap Prod.fst =
      ((r.faces.filter fun f => !decide (d ∈ f.1)).flatMap Prod.fst).map (r.graph.leafRank d) := by
  obtain ⟨U, cz, th, -, -, -, -, -, -, -, E, c, hf, -⟩ := wlpStep_parts h
  rw [hf]
  induction r.faces with
  | nil => rfl
  | cons f fs ih =>
    rw [List.filterMap_cons, List.filter_cons]
    by_cases hd : d ∈ f.1
    · simp only [hd, ite_true, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]; exact ih
    · by_cases hk : r.graph.leafKi d ∈ f.1 <;>
        simp only [hd, hk, ite_true, ite_false, decide_false, Bool.not_false, List.flatMap_cons, List.map_append, ih]

/-- **The darts of the faces after the move are distinct and in range, with one entry each**, when the faces other
than the bigon have surviving darts only. -/
theorem wlpStep_facesNodup (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r')
    (hkeep : ∀ f ∈ r.faces, d ∉ f.1 → ∀ i ∈ f.1, r.graph.leafKeep d i = true) :
    (r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
      ∀ f ∈ r'.faces, f.2.1.length = f.1.length := by
  obtain ⟨h₁, h₂, h₃⟩ := hI.facesNodup
  have hg := (wlpStep_eq h).1
  refine ⟨?_, ?_, ?_⟩
  · rw [wlpStep_faces_darts h]
    refine leafRank_nodup _ _ (h₁.sublist (List.Sublist.flatMap (List.filter_sublist) _)) ?_
    intro i hi
    obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨hf, hdf⟩ := List.mem_filter.mp hf
    exact hkeep f hf (by simpa using hdf) i hi
  · intro f hf i hi
    obtain ⟨f₀, hf₀, hd, e, -, -⟩ := wlpStep_mem_faces h f hf
    rw [e, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [hg, leafGraph_count_eq]
    exact rankBelow_lt _ (h₂ f₀ hf₀ j hj) (hkeep f₀ hf₀ hd j hj)
  · intro f hf
    obtain ⟨f₀, hf₀, -, e, hl, -⟩ := wlpStep_mem_faces h f hf
    rw [hl, e, List.length_map, h₃ f₀ hf₀]

/-! ## Leaves and corners -/

theorem hubAfter_leaves (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) : (hubAfter ro th).leaves ≤ 1 + th.leaves := by
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, t, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; simp [RTree.leaves, RForest.leaves]
  · rw [e]; simp [RTree.leaves, RForest.leaves]
  · rw [e]; simp [RForest.leaves]
  · rw [e]; simp [RTree.leaves]

theorem hubAfter_corners (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) : (hubAfter ro th).corners = th.corners := by
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, t, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; simp [RTree.corners, RForest.corners]
  · rw [e]; simp [RTree.corners, RForest.corners]
  · rw [e]; simp [RForest.corners]
  · rw [e]; simp [RTree.corners]

theorem hubSplit_leaves_corners {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) : t.leaves = 1 + th.leaves ∧ t.corners = 1 + th.corners :=
  ⟨(leafHub_rest h).2.2.2.1, (leafHub_rest h).2.2.2.2.1⟩

theorem Record.treeLeaves_eq_rtrees (r : Record) : r.treeLeaves = (r.rtrees.map RTree.leaves).sum := rfl

theorem Record.treeCorners_eq_rtrees (r : Record) : r.treeCorners = (r.rtrees.map RTree.corners).sum := rfl

/-- **The move does not add tree leaves**: the hub loses the corner leaf of `P_z` and gains at most the readout
leaf. -/
theorem wlpStep_treeLeaves_le (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hc : r.graph.FromMap)
    (hd : d < r.graph.count) (hl : r.graph.L d ≠ d) (hvk : (r.vertexTrees.map Prod.fst).Nodup)
    (hleaf : (d, r.vertexTreeAt d) ∈ r.vertexTrees)
    (hns : ∀ s ∈ r.stretches, s.1 ≠ d ∧ s.1 ≠ r.graph.leafR₂ d)
    (hk : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true)
    (hsh : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true) : r'.treeLeaves ≤ r.treeLeaves := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hp := wlpStep_rtrees_perm hI h hc hd hl hvk hleaf hns hk hsh hs
  rw [Record.treeLeaves_eq_rtrees, Record.treeLeaves_eq_rtrees, (hp.map RTree.leaves).sum_eq, wlpStep_rtrees h hs]
  simp only [List.map_cons, List.sum_cons]
  have := hubAfter_leaves (r.leafReadout lk d) th
  have := (hubSplit_leaves_corners hs).1
  have e : (RTree.equality th).leaves = th.leaves := rfl
  omega

/-- **The corner leaves and the vertices after the move**: one corner leaf (that of `P_z`) and one vertex (the leaf)
fewer. -/
theorem wlpStep_corners_vertices (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hc : r.graph.FromMap)
    (hd : d < r.graph.count) (hl : r.graph.L d ≠ d) (hvk : (r.vertexTrees.map Prod.fst).Nodup)
    (hleaf : (d, r.vertexTreeAt d) ∈ r.vertexTrees)
    (hns : ∀ s ∈ r.stretches, s.1 ≠ d ∧ s.1 ≠ r.graph.leafR₂ d)
    (hk : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true)
    (hsh : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true) :
    r'.treeCorners + 1 = r.treeCorners ∧ r'.vertexTrees.length + 1 = r.vertexTrees.length := by
  obtain ⟨U, cz, th, hs, -, hv, -⟩ := wlpStep_parts h
  have hp := wlpStep_rtrees_perm hI h hc hd hl hvk hleaf hns hk hsh hs
  refine ⟨?_, ?_⟩
  · rw [Record.treeCorners_eq_rtrees, Record.treeCorners_eq_rtrees, (hp.map RTree.corners).sum_eq,
      wlpStep_rtrees h hs]
    simp only [List.map_cons, List.sum_cons]
    rw [hubAfter_corners, (hubSplit_leaves_corners hs).2]
    omega
  · have hdist := hc.leaf_distinct hd hl
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at hdist
    have h₁ : r.vertexTrees.lookup (r.graph.leafR₂ d) = some (r.vertexTreeAt (r.graph.leafR₂ d)) :=
      lookup_eq_vertexTreeAt (lookup_isSome_of_mem (hub_mem_trees hs))
    have h₂ : r.vertexTrees.lookup d = some (r.vertexTreeAt d) :=
      lookup_eq_vertexTreeAt (lookup_isSome_of_mem hleaf)
    have pv := perm_lookups_filter r.vertexTrees hvk [r.graph.leafR₂ d, d] (by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact fun e => hdist.1.2.2 e.symm)
    simp only [List.filterMap_cons, h₁, h₂, List.filterMap_nil] at pv
    have hlen := pv.length_eq
    rw [hv, Record.leafVertexTrees]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hlen ⊢
    have e : (r.vertexTrees.filter fun v => !(decide (v.1 = d) || decide (v.1 = r.graph.leafR₂ d))) =
        r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d]) :=
      List.filter_congr fun v _ => by
        by_cases h₁ : v.1 = d <;> by_cases h₂ : v.1 = r.graph.leafR₂ d <;> simp [h₁, h₂]
    rw [e]; omega

end SymPlGH.Paper.Section14Record
