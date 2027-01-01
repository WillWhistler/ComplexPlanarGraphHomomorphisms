module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormView

/-!
# The steps of the normal form without a merging (Lemma 14.8, Lemma 14.23)

Two cases of the normal form after the contraction write no new node. When the interval has no piece, the two trees
stand side by side, and removing the two sides of the crossing `K₀` from the entries gives the entries without them:
the contraction with its cups has the items of the contraction before the normal form (`m2_nil_sameItems`). When the
tree of `x` is a leg that ends nowhere and the interval has a piece, the normal form removes the crossing `K₀` with
its two sides (`m2_dead_stubAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {V rs r₁ : Record} {d : ℕ}

/-! ## The trees of the contraction before the normal form -/

/-- **The trees of the moved interval are trees of the record.** -/
theorem interval_mem_rtrees {g : Bool × RTree} (hg : g ∈ V.m2Interval (V.m2z d)) : g.2 ∈ V.rtrees := by
  simp only [Record.m2Interval, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact stretch_mem_rtrees_d hg
  · split at hg
    · simp at hg
    · rename_i hne
      simp only [List.mem_singleton] at hg
      subst hg
      cases hf : V.vertexTrees.find? fun v => V.atVertex v.1 (V.m2z d) with
      | none =>
        exfalso; apply hne
        simp only [Record.treeAt, hf, Option.getD_none]; rfl
      | some w =>
        have hw : V.treeAt (V.m2z d) = w := by simp only [Record.treeAt, hf, Option.getD_some]
        rw [hw]
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
  · exact stretch_mem_rtrees_d hg

/-- **The trees of the contraction before the normal form**: the merged tree, then trees of the record. -/
theorem m2Subdiv_trees (hs : m2Subdiv V d = some rs) :
    ∃ X, rs.trees = m2Merge (intervalPieces (V.m2Fz d)) (2 * V.keyBound) (V.m2Wy d).2 (V.m2Tx d) (V.m2Tx' d) :: X ∧
      ∀ t ∈ X, t ∈ V.rtrees := by
  unfold m2Subdiv at hs
  simp only [Option.some.injEq] at hs
  subst hs
  refine ⟨_, rfl, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact List.mem_append_left _ (List.mem_map.mpr ⟨w, (List.mem_filter.mp hw).1, rfl⟩)
  · obtain ⟨s, hs', ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp hg with hg | hg
    · exact stretch_mem_rtrees_d hg
    · split at hg
      · exact interval_mem_rtrees hg
      · simp at hg

/-! ## An interval without a piece -/

/-- **Without a piece the normal form has the items of the contraction before it**, when the two re-rooted trees are
in normal form and the old items, re-labelled, and the moved items are not sides of `K₀`. -/
theorem m2_nil_sameItems (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) = []) (htx : (V.m2Tx d).VertexNormal) (htx' : (V.m2Tx' d).VertexNormal)
    (hold : ∀ f ∈ V.faces, ∀ j, ∀ it ∈ faceItems f j,
      (relabel V.keyBound ((V.m2Tx d).keys ++ (V.m2Tx' d).keys) it).key ≠ 2 * V.keyBound)
    (hmoved : ∀ it ∈ intervalItems (V.m2Fz d), it.key ≠ 2 * V.keyBound)
    (hna : ∀ f ∈ V.faces, V.m2Ra d = V.graph.L (V.graph.R (V.m2z d)) → V.graph.L (V.graph.R (V.m2z d)) ∈ f.1 →
      (V.stretchItems (V.graph.R (V.m2Ra d))).length ≤ (faceItems f (V.graph.L (V.graph.R (V.m2z d)))).length) :
    Record.SameItems rs r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  have hnf : V.m2Nf d = (RTree.equality (.cons (V.m2Tx d) (.cons (V.m2Tx' d) .nil))).norm
      ((V.m2Wy d).1, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf m2Merge; rw [if_pos hps]
  have hsteps : (V.m2Nf d).2.2 = [] := by rw [hnf]; exact (side_norm_items htx htx' _).2
  have hE : ∀ f ∈ V.faces, ∀ i ∈ f.1, V.m2FaceE d f i = V.m2SubE d f i := by
    intro f hf i hi
    rw [m2FaceE_eq, m2St_of_nil hps, hsteps]
    unfold Record.m2SubE
    rw [if_pos hps]
    simp only [fuseSteps, List.foldl_cons, List.foldl_nil]
    exact fuse_stub_m2Entry 0 false
      (fun j it hit => by
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
        exact hold f hf j it₀ hit₀) hmoved i
      (fun hr hL => by rw [List.length_map]; exact hna f hf (hr ▸ hL) (hL ▸ hi))
  have hfaces : r₁.faces = rs.faces := by
    rw [hf₁, hfs]
    refine List.map_congr_left fun f hf => ?_
    unfold Record.m2Face Record.m2SubFace
    congr 2
    exact List.map_congr_left fun i hi => hE f hf i (List.mem_filter.mp hi).1
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) (2 * V.keyBound) (V.m2Wy d).2 (V.m2Tx d) (V.m2Tx' d) =
      RTree.equality (.cons (V.m2Tx d) (.cons (V.m2Tx' d) .nil)) := by
    unfold m2Merge; rw [if_pos hps]
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨hc, hr⟩ := side_norm_parts htx htx' ((V.m2Wy d).1, 2 * V.keyBound + 1)
  exact sameItems_of_head hrs hr₁ hst hp he hfaces hfm hc hr

/-! ## A leg that ends nowhere -/

theorem getD_map_faces (l : List (List ℕ × List (List RItem) × ℕ)) (F : List RItem → List RItem) (i : ℕ) :
    (l.map fun f => (f.1, f.2.1.map F, f.2.2)).getD i ([], [], 0) =
      ((l.getD i ([], [], 0)).1, (l.getD i ([], [], 0)).2.1.map F, (l.getD i ([], [], 0)).2.2) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

theorem crossingsKN_keys (t : RTree) : ∀ c ∈ t.crossingsKN, c.1 ∈ t.keys := by
  intro c hc
  rw [← RTree.crossT_kn] at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  exact RTree.crossT_keys t c' hc'

/-- **When the tree of `x` is a leg that ends nowhere and the interval has a piece, the normal form removes the
crossing `K₀` over it with its two sides** (`Record.StubAt`). -/
theorem m2_dead_stubAt (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) (htx : V.m2Tx d = .equality .nil) (htx' : (V.m2Tx' d).VertexNormal)
    (hk' : ∀ κ ∈ (V.m2Tx' d).keys, κ < 2 * V.keyBound)
    (hold : ∀ f ∈ V.faces, ∀ j, ∀ it ∈ faceItems f j,
      (relabel V.keyBound ((V.m2Tx d).keys ++ (V.m2Tx' d).keys) it).key ≠ 2 * V.keyBound)
    (hmoved : ∀ it ∈ intervalItems (V.m2Fz d), it.key ≠ 2 * V.keyBound) :
    Record.StubAt rs r₁ (2 * V.keyBound) (V.m2Wy d).2 := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  obtain ⟨X₀, hX₀, hXt⟩ := m2Subdiv_trees hs
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) = m2Raw K₀ Y (.equality .nil) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.equality .nil) (V.m2Tx' d)).norm ((V.m2Wy d).1, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  have hsteps : V.m2St d = [.stub K₀ Y false] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y (Or.inr rfl) htx' _).2]
    rfl
  have hface : ∀ f ∈ V.faces, V.m2Face d f =
      ((V.m2SubFace d f).1, (V.m2SubFace d f).2.1.map (List.filter fun it => !stubTest K₀ it), (V.m2SubFace d f).2.2) := by
    intro f _
    unfold Record.m2Face Record.m2SubFace
    simp only [List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  have hfaces : r₁.faces = rs.faces.map fun f => (f.1, f.2.1.map (List.filter fun it => !stubTest K₀ it), f.2.2) := by
    rw [hf₁, hfs, List.map_map]
    exact List.map_congr_left fun f hf => hface f hf
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  rw [hmg, hX] at hX₀
  have hXt' : ∀ t ∈ X, t ∈ V.rtrees := (List.cons.inj hX₀).2 ▸ hXt
  obtain ⟨hc₁, hr₁', hc, hr⟩ := dead_norm_parts K₀ Y htx' ((V.m2Wy d).1, 2 * V.keyBound + 1)
  -- the keys other than `K₀`
  have hfresh : ∀ c ∈ (V.m2Tx' d).crossingsKN ++ X.flatMap RTree.crossingsKN, c.1 ≠ K₀ := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have := hk' _ (crossingsKN_keys _ c hc); omega
    · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
      have := lt_keyBound_d V (hXt' t ht) (crossingsKN_keys t c hct); omega
  have hfreshR : ∀ c ∈ (V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND, c.1 ≠ K₀ := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · have := hk' _ (RTree.readouts_keys _ c hc); omega
    · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
      have := lt_keyBound_d V (hXt' t ht) (RTree.readouts_keys t c hct); omega
  have hkn₀ : (m2Raw K₀ Y (.equality .nil) (V.m2Tx' d)).crossingsKN = (K₀, Y) :: (V.m2Tx' d).crossingsKN := by
    rw [← RTree.crossT_kn, hc, List.map_cons, RTree.crossT_kn]
  have hki₀ : (m2Raw K₀ Y (.equality .nil) (V.m2Tx' d)).crossingsKI = (K₀, false) :: (V.m2Tx' d).crossingsKI := by
    rw [← RTree.crossT_ki, hc, List.map_cons, RTree.crossT_ki]
  have hkn₁ : ((m2Raw K₀ Y (.equality .nil) (V.m2Tx' d)).norm ((V.m2Wy d).1, 2 * V.keyBound + 1)).1.crossingsKN =
      (V.m2Tx' d).crossingsKN := by rw [← RTree.crossT_kn, hc₁, RTree.crossT_kn]
  have hki₁ : ((m2Raw K₀ Y (.equality .nil) (V.m2Tx' d)).norm ((V.m2Wy d).1, 2 * V.keyBound + 1)).1.crossingsKI =
      (V.m2Tx' d).crossingsKI := by rw [← RTree.crossT_ki, hc₁, RTree.crossT_ki]
  have eC : Record.crossingItems rs = (K₀, Y) :: ((V.m2Tx' d).crossingsKN ++ X.flatMap RTree.crossingsKN) := by
    unfold Record.crossingItems; rw [hX, List.flatMap_cons, hkn₀]; rfl
  have eC₁ : Record.crossingItems r₁ = (V.m2Tx' d).crossingsKN ++ X.flatMap RTree.crossingsKN := by
    unfold Record.crossingItems; rw [hX₁, List.flatMap_cons, hkn₁]
  have eR : Record.readoutItems rs = (V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND := by
    unfold Record.readoutItems; rw [hX, List.flatMap_cons, hr]
  have eR₁ : Record.readoutItems r₁ = (V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND := by
    unfold Record.readoutItems; rw [hX₁, List.flatMap_cons, hr₁']
  have eI : Record.crossingInvs rs = (K₀, false) :: ((V.m2Tx' d).crossingsKI ++ X.flatMap RTree.crossingsKI) := by
    unfold Record.crossingInvs; rw [hX, List.flatMap_cons, hki₀]; rfl
  have eI₁ : Record.crossingInvs r₁ = (V.m2Tx' d).crossingsKI ++ X.flatMap RTree.crossingsKI := by
    unfold Record.crossingInvs; rw [hX₁, List.flatMap_cons, hki₁]
  refine
    { program := hp
      exprs := he
      forms := hfm
      facesLen := by rw [hfaces, List.length_map]
      darts := fun f => by rw [hfaces, getD_map_faces]
      content := fun f => by unfold Record.faceContent; rw [hfaces, getD_map_faces]
      items := fun f => by rw [hfaces, getD_map_faces]
      crossings := ?_
      readouts := by rw [eR, eR₁]
      invs := fun κ hκ => by
        have hb : (κ == K₀) = false := beq_eq_false_iff_ne.mpr hκ
        rw [eI, eI₁]
        simp [List.lookup, hb]
      sideNodes := fun f it hit hst => by
        rw [hfs] at hit
        rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hit
        cases hg : V.faces[f]? with
        | none => rw [hg] at hit; simp at hit
        | some f₀ =>
          rw [hg] at hit
          simp only [Option.map_some, Option.getD_some, Record.m2SubFace, List.mem_flatten, List.mem_map] at hit
          obtain ⟨_, ⟨i, -, rfl⟩, hit⟩ := hit
          have hf₀ : f₀ ∈ V.faces := List.mem_of_getElem? hg
          unfold Record.m2SubE at hit
          rw [if_neg hps] at hit
          have hk : it.key = K₀ := by simp [stubTest] at hst; exact hst.1
          rcases mem_m2Entry hit with h | ⟨-, h | h⟩ | ⟨-, h | h⟩
          · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp h; exact absurd hk (hold f₀ hf₀ _ it₀ hit₀)
          · rw [h]
          · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop h)
            exact absurd hk (hold f₀ hf₀ _ it₀ hit₀)
          · exact absurd hk (hmoved it h)
          · rw [h]
      cross := by rw [eC]; exact List.mem_cons_self
      crossUniq := fun p hp' => by
        rw [eC] at hp'
        rcases List.mem_cons.mp hp' with h | h
        · exact (Prod.mk.inj h).2
        · exact absurd rfl (hfresh _ h)
      noRead := fun p d' h => by rw [eR] at h; exact hfreshR _ h rfl
      inv := by rw [eI]; simp [List.lookup] }
  rw [eC, eC₁, List.filter_cons]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  symm
  apply List.filter_eq_self.mpr
  intro c hc
  simpa using hfresh c hc

end SymPlGH.Paper.Section14Record
