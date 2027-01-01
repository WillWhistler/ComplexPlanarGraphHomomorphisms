module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePost

/-!
# The crossings, readout leaves and passages of a key kept by the merge (proof of Lemma 14.23)

The crossings of the trees before the normal forms (`Record.sbPreTrees`) are the crossings of the record before the
move, flipped at the keys of the two paths, and the new crossings of the grafts (`Record.sbPre_cross_iff`): the other
vertex trees and the surviving hanging trees keep theirs, the new trees at `x` and `y` carry the crossings of the
re-rooted trees of `x` and `y` and of their grafts, and the grafts carry the trees of `J I` and the new crossings.
The record before the juxtaposition has the same crossings (`Record.sbPreMerge_cross_iff`): its vertex trees are
re-rooted, the new crossings stand as trees of their own, and all hanging trees stay. Both have the readout leaves
of the record before the move. The keys of the trees before the normal forms being distinct, each key has one
crossing there, so the passage of a key is the same in both records. Hence a key other than that of a removed
crossing has the same crossings, readout leaves and side letters after the merge as before it
(`Record.sbPost_sideAgree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Grafts -/

theorem xgR_ct {key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} {c : ℕ × ℕ × Bool}
    (hc : c ∈ (xgR key p fs).crossT) : (∃ P, p = some P ∧ c = (key, P, true)) ∨ ∃ f ∈ fs, c ∈ f.2.crossT := by
  have hf : ∀ c ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).crossT,
      ∃ f ∈ fs, c ∈ f.2.crossT := by
    intro c hc
    rw [RForest.crossT_ofListS] at hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact ⟨f, (List.mem_filter.mp hf).1, hct⟩
  cases p with
  | none => exact .inr (hf c (by simpa [xgR, RTree.crossT] using hc))
  | some P =>
    simp only [xgR, RTree.crossT, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact .inl ⟨P, rfl, rfl⟩
    · exact .inr (hf c hc)

theorem xgR_rd {key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ (xgR key p fs).readoutsKND) : ∃ f ∈ fs, x ∈ f.2.readoutsKND := by
  have hf : ∀ x ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).readoutsKND,
      ∃ f ∈ fs, x ∈ f.2.readoutsKND := by
    intro x hx
    rw [RForest.readoutsKND_ofListS] at hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact ⟨f, (List.mem_filter.mp hf).1, hxt⟩
  cases p with
  | none => exact hf x (by simpa [xgR, RTree.readoutsKND] using hx)
  | some P => exact hf x (by simpa [xgR, RTree.readoutsKND] using hx)

theorem ygR_ct : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ c ∈ (ygR fs keys nodes).crossT,
      c ∈ (sbStretchCross fs keys nodes).flatMap (fun e => e.2.crossT) ∨ ∃ f ∈ fs, c ∈ f.2.crossT
  | [], _, _, c, hc => by simp [ygR, RTree.crossT, RForest.crossT] at hc
  | f :: fs, keys, nodes, c, hc => by
    by_cases h : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by simp [ygR, h]
      have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e] at hc; rw [e']
      simp only [RTree.crossT, RForest.crossT, List.append_nil, List.mem_append] at hc
      rcases hc with hc | hc
      · exact .inr ⟨f, List.mem_cons_self, hc⟩
      · rcases ygR_ct fs keys nodes c hc with h' | ⟨g, hg, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e] at hc; rw [e']
        rcases ygR_ct fs keys.tail nodes.tail c hc with h' | ⟨g, hg, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩
      | some p =>
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e] at hc; rw [e']
        simp only [RTree.crossT, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact .inl (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, by simp [RTree.crossT, RForest.crossT]⟩)
        · rcases ygR_ct fs keys.tail nodes.tail c hc with h' | ⟨g, hg, h'⟩
          · obtain ⟨e₀, he₀, hc₀⟩ := List.mem_flatMap.mp h'
            exact .inl (List.mem_flatMap.mpr ⟨e₀, List.mem_cons_of_mem _ he₀, hc₀⟩)
          · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩

theorem ygR_rd : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ x ∈ (ygR fs keys nodes).readoutsKND, ∃ f ∈ fs, x ∈ f.2.readoutsKND
  | [], _, _, x, hx => by simp [ygR, RTree.readoutsKND, RForest.readoutsKND] at hx
  | f :: fs, keys, nodes, x, hx => by
    have tail : ∀ ks ns, ∀ x ∈ (ygR fs ks ns).readoutsKND, ∃ g ∈ f :: fs, x ∈ g.2.readoutsKND := fun ks ns x hx => by
      obtain ⟨g, hg, h'⟩ := ygR_rd fs ks ns x hx; exact ⟨g, List.mem_cons_of_mem _ hg, h'⟩
    unfold ygR at hx
    split at hx
    · simp only [RTree.readoutsKND, RForest.readoutsKND, List.append_nil, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨f, List.mem_cons_self, hx⟩
      · exact tail _ _ x hx
    · split at hx
      · simp only [RTree.readoutsKND] at hx; exact tail _ _ x hx
      · exact tail _ _ x hx

theorem sbStretchCross_in_ygR : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ c ∈ (sbStretchCross fs keys nodes).flatMap (fun e => e.2.crossT), c ∈ (ygR fs keys nodes).crossT
  | [], _, _, c, hc => by simp [sbStretchCross] at hc
  | f :: fs, keys, nodes, c, hc => by
    by_cases h : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by simp [ygR, h]
      have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e]; rw [e'] at hc
      simp only [RTree.crossT, RForest.crossT, List.append_nil, List.mem_append]
      exact .inr (sbStretchCross_in_ygR fs keys nodes c hc)
    · have hf : f.1 = false := by simpa using h
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e]; rw [e'] at hc
        exact sbStretchCross_in_ygR fs keys.tail nodes.tail c hc
      | some p =>
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf, hn]
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e]; rw [e'] at hc
        simp only [List.flatMap_cons, List.mem_append] at hc
        simp only [RTree.crossT, List.mem_cons]
        rcases hc with hc | hc
        · simp [RTree.crossT, RForest.crossT] at hc; exact .inl (by rw [hc, List.headD_eq_head?_getD])
        · exact .inr (sbStretchCross_in_ygR fs keys.tail nodes.tail c hc)

/-! ## Lookups -/

theorem mem_of_lookup_sb : ∀ (l : List (ℕ × Bool)) {a : ℕ} {b : Bool}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, a, b, h => by
    by_cases hk : a = k
    · subst hk; rw [lookup_cons_self_sb] at h; cases h; exact List.mem_cons_self
    · rw [lookup_cons_ne_sb l hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_sb l h)

theorem lookup_congr_sb {l l' : List (ℕ × Bool)} {a : ℕ} (hm : ∀ v, (a, v) ∈ l ↔ (a, v) ∈ l')
    (hf : ∀ v w, (a, v) ∈ l → (a, w) ∈ l → v = w) : l.lookup a = l'.lookup a := by
  cases h : l.lookup a with
  | none =>
    cases h' : l'.lookup a with
    | none => rfl
    | some w =>
      obtain ⟨u, hu⟩ := lookup_some_of_mem_sb l ((hm w).mpr (mem_of_lookup_sb l' h'))
      rw [h] at hu; cases hu
  | some v =>
    have hv := mem_of_lookup_sb l h
    obtain ⟨w, hw⟩ := lookup_some_of_mem_sb l' ((hm v).mp hv)
    rw [hw, hf v w hv ((hm w).mpr (mem_of_lookup_sb l' hw))]

namespace Record

variable {r : Record} {d : ℕ} (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- The crossings of the record before the move, flipped at the keys of the two paths. -/
abbrev sbOldT (r : Record) (d : ℕ) : List (ℕ × ℕ × Bool) :=
  (r.trees.flatMap RTree.crossT).map (crossFlip r.sbKeyBound (sbPath r d))

/-- The new crossings of the grafts. -/
abbrev sbNewT (r : Record) (d : ℕ) : List (ℕ × ℕ × Bool) := (r.sbNewCross d).flatMap fun e => e.2.crossT

omit h in
theorem sb_off_flip {t : RTree} (hoff : ∀ κ ∈ t.keys, κ ∉ sbPath r d) {c : ℕ × ℕ × Bool} (hc : c ∈ t.crossT) :
    crossFlip r.sbKeyBound (sbPath r d) c = c := by
  unfold crossFlip
  rw [if_neg (hoff c.1 (RTree.key_mem_of_crossData t c (by rw [RTree.crossData_eq_crossT]; exact hc)))]

theorem sb_stretch_tree_old {t : RTree} (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd)
    {c : ℕ × ℕ × Bool} (hc : c ∈ t.crossT) : c ∈ sbOldT r d := by
  refine List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, List.mem_append_right _ ht, hc⟩, ?_⟩
  exact sb_off_flip hI (sb_stretch_off hI h ht) hc

theorem sb_JI_tree_old {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I)
    {c : ℕ × ℕ × Bool} (hc : c ∈ f.2.crossT) : c ∈ sbOldT r d := by
  refine sb_stretch_tree_old hI h ?_ hc
  rcases List.mem_append.mp hf with hf | hf
  · exact mem_stretches_lookup_sb r _ f hf
  · exact mem_stretches_lookup_sb r _ f hf

theorem sb_vx_old {c : ℕ × ℕ × Bool} (hc : c ∈ (r.sbParts d).vx.1.2.crossT) : c ∈ sbOldT r d := by
  rw [← RTree.crossData_eq_crossT] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp ((sbRr_x_cross hI h).subset hc)
  refine List.mem_map.mpr ⟨c₀, ?_, rfl⟩
  have hm : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
  rw [RTree.crossData_eq_crossT] at hc₀
  exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), hc₀⟩

theorem sb_vy_old {c : ℕ × ℕ × Bool} (hc : c ∈ (r.sbParts d).vy.1.2.crossT) : c ∈ sbOldT r d := by
  rw [← RTree.crossData_eq_crossT] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp ((sbRr_y_cross hI h).subset hc)
  refine List.mem_map.mpr ⟨c₀, ?_, rfl⟩
  have hm : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
  rw [RTree.crossData_eq_crossT] at hc₀
  exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), hc₀⟩

theorem sb_other_old {k : ℕ} (hk : k < r.vertexTrees.length) (h1 : k ≠ (r.sbParts d).ix) (h2 : k ≠ (r.sbParts d).iy)
    {c : ℕ × ℕ × Bool} (hc : c ∈ (r.vertexTrees.getD k (0, .equality .nil)).2.crossT) : c ∈ sbOldT r d := by
  refine List.mem_map.mpr ⟨c, ?_, sb_off_flip hI (sb_other_off hI h hk h1 h2) hc⟩
  have hm : r.vertexTrees.getD k (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
  exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), hc⟩

/-- The vertex trees before the normal forms, by parts. -/
theorem sbPre_vertex_perm {β : Type} (g : RTree → List β) :
    ((((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.sbTx d)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, r.sbTy d)).map Prod.snd).flatMap g).Perm
      ((((List.range r.vertexTrees.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
        fun k => (r.vertexTrees.getD k (0, .equality .nil)).2).flatMap g ++ (g (r.sbTx d) ++ g (r.sbTy d))) := by
  set V' := (r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.sbTx d)).set (r.sbParts d).iy
    ((r.sbParts d).vy.1.1, r.sbTy d) with hV'
  have hl : V'.length = r.vertexTrees.length := by simp [hV']
  have hv := flatMap_perm_two V' (fun v => g v.2) (0, .equality .nil) (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have hgx : V'.getD (r.sbParts d).ix (0, .equality .nil) = ((r.sbParts d).vx.1.1, r.sbTx d) := by
    rw [hV', list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt),
      List.getElem_set_self]
  have hgy : V'.getD (r.sbParts d).iy (0, .equality .nil) = ((r.sbParts d).vy.1.1, r.sbTy d) := by
    rw [hV', List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]
  rw [hgx, hgy, hl] at hv
  rw [List.flatMap_map]
  refine hv.trans (List.Perm.append (List.Perm.of_eq ?_) (List.Perm.refl _))
  rw [List.flatMap_map, List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  simp only [List.mem_filter, decide_eq_true_eq] at hk
  rw [hV', list_getD_set_ne _ _ _ (Ne.symm hk.2.2), list_getD_set_ne _ _ _ (Ne.symm hk.2.1)]

/-- **The crossings before the normal forms**: the old ones flipped at the paths, and the new crossings. -/
theorem sbPre_cross_iff (c : ℕ × ℕ × Bool) :
    c ∈ (r.sbPreTrees d).flatMap RTree.crossT ↔ c ∈ sbOldT r d ∨ c ∈ sbNewT r d := by
  constructor
  · intro hc
    unfold sbPreTrees sbTreesWith at hc
    rw [List.flatMap_append, List.mem_append] at hc
    rcases hc with hc | hc
    · rcases List.mem_append.mp ((sbPre_vertex_perm hI h RTree.crossT).subset hc) with hc | hc
      · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
        exact .inl (sb_other_old hI h hk.1 hk.2.1 hk.2.2 hct)
      · rcases List.mem_append.mp hc with hc | hc
        · unfold Record.sbTx at hc
          rcases (RTree.mem_crossT_substCorner _ _ _ c).mp hc with hc | ⟨-, hc⟩
          · exact .inl (sb_vx_old hI h hc)
          · have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1
                ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
            rw [hxg] at hc
            rcases xgR_ct hc with ⟨P', hP, rfl⟩ | ⟨f, hf, hcf⟩
            · refine .inr (List.mem_flatMap.mpr ⟨(0, RTree.crossing (2 * r.sbKeyBound) P' true (.equality .nil)),
                ?_, by simp [RTree.crossT, RForest.crossT]⟩)
              unfold sbNewCross; rw [hP]; simp
            · exact .inl (sb_JI_tree_old hI h hf hcf)
        · unfold Record.sbTy at hc
          rcases (RTree.mem_crossT_substCorner _ _ _ c).mp hc with hc | ⟨-, hc⟩
          · exact .inl (sb_vy_old hI h hc)
          · have hyg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) (r.sbLeftKeys d)
                (r.sbParts d).sL.1 := rfl
            rw [hyg] at hc
            rcases ygR_ct _ _ _ c hc with hc' | ⟨f, hf, hcf⟩
            · obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc'
              exact .inr (List.mem_flatMap.mpr ⟨e, by unfold sbNewCross; exact List.mem_append_right _ he, hce⟩)
            · exact .inl (sb_JI_tree_old hI h hf hcf)
    · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      exact .inl (sb_stretch_tree_old hI h (List.mem_flatMap.mpr ⟨s, (List.mem_filter.mp hs).1, ht⟩) hct)
  · rintro (hc | hc)
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact sb_cross_pre h hI c₀ hc₀
    · obtain ⟨e, he, hce⟩ := List.mem_flatMap.mp hc
      have hx : (r.graph.sbCname (r.graph.sbP d)) ∈ (r.sbParts d).vx.1.2.cornerNames :=
        List.count_pos_iff.mp (by rw [h.cornerP]; omega)
      have hy : (r.graph.sbCname (r.graph.sbQ d)) ∈ (r.sbParts d).vy.1.2.cornerNames :=
        List.count_pos_iff.mp (by rw [h.cornerQ]; omega)
      unfold sbNewCross at he
      rcases List.mem_append.mp he with he | he
      · cases hs : (r.sbParts d).sI.1 with
        | none => rw [hs] at he; simp at he
        | some P' =>
          rw [hs] at he; simp only [List.mem_singleton] at he; subst he
          simp only [RTree.crossT, RForest.crossT, List.mem_singleton] at hce; subst hce
          refine sb_mem_pre (sbTx_mem_pre h) ?_
          unfold Record.sbTx
          refine (RTree.mem_crossT_substCorner _ _ _ _).mpr (.inr ⟨hx, ?_⟩)
          have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1
              ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
          rw [hxg, hs]; simp [xgR, RTree.crossT]
      · refine sb_mem_pre (sbTy_mem_pre h) ?_
        unfold Record.sbTy
        refine (RTree.mem_crossT_substCorner _ _ _ _).mpr (.inr ⟨hy, ?_⟩)
        exact sbStretchCross_in_ygR _ _ _ c (List.mem_flatMap.mpr ⟨e, he, hce⟩)

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **The crossings of the record before the juxtaposition**: the old ones flipped at the paths, and the new
crossings. -/
theorem sbPreMerge_cross_iff (c : ℕ × ℕ × Bool) :
    c ∈ (r.sbPreMerge d ops).trees.flatMap RTree.crossT ↔ c ∈ sbOldT r d ∨ c ∈ sbNewT r d := by
  have hv := sbRr_vcross hI h ops
  rw [sbPreMerge_trees]
  simp only [List.map_append, List.flatMap_append, List.mem_append, List.flatMap_map]
  constructor
  · rintro ((hc | hc) | hc)
    · have hc' : c ∈ (r.sbRr d ops).vertexTrees.flatMap fun v => v.2.crossData := by
        show c ∈ (r.sbRrTrees d).flatMap fun v => v.2.crossData
        simpa only [RTree.crossData_eq_crossT] using hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (hv.subset hc')
      obtain ⟨v, hvm, hcv⟩ := List.mem_flatMap.mp hc₀
      rw [RTree.crossData_eq_crossT] at hcv
      exact .inl (List.mem_map.mpr ⟨c₀, List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hvm),
        hcv⟩, rfl⟩)
    · exact .inr hc
    · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
      exact .inl (sb_stretch_tree_old hI h ht hct)
  · rintro (hc | hc)
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc₀
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp ht
        have hm : crossFlip r.sbKeyBound (sbPath r d) c₀ ∈
            (r.vertexTrees.flatMap fun v => v.2.crossData).map (crossFlip r.sbKeyBound (sbPath r d)) :=
          List.mem_map.mpr ⟨c₀, List.mem_flatMap.mpr ⟨v, hvm, by rw [RTree.crossData_eq_crossT]; exact hct⟩, rfl⟩
        have hm' := hv.symm.subset hm
        refine .inl (.inl ?_)
        have : ((r.sbRr d ops).vertexTrees.flatMap fun v => v.2.crossData) =
            (r.sbRrTrees d).flatMap fun v => v.2.crossT := by
          show ((r.sbRrTrees d).flatMap fun v => v.2.crossData) = _
          simp only [RTree.crossData_eq_crossT]
        rw [this] at hm'; exact hm'
      · refine .inr (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
        rw [sb_off_flip hI (sb_stretch_off hI h ht) hct]; exact hct
    · exact .inl (.inr hc)

/-- **The readout leaves before the normal forms** are the old ones. -/
theorem sbPre_reads_iff (x : ℕ × ℕ × ℕ) :
    x ∈ (r.sbPreTrees d).flatMap RTree.readoutsKND ↔ x ∈ r.trees.flatMap RTree.readoutsKND := by
  refine ⟨fun hx => ?_, fun hx => sb_reads_pre h x hx⟩
  have memV : ∀ k, k < r.vertexTrees.length → ∀ x ∈ (r.vertexTrees.getD k (0, .equality .nil)).2.readoutsKND,
      x ∈ r.trees.flatMap RTree.readoutsKND := fun k hk x hx => by
    have hm : r.vertexTrees.getD k (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), hx⟩
  have memJI : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.readoutsKND,
      x ∈ r.trees.flatMap RTree.readoutsKND := fun f hf x hx => by
    refine List.mem_flatMap.mpr ⟨f.2, List.mem_append_right _ ?_, hx⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact mem_stretches_lookup_sb r _ f hf
    · exact mem_stretches_lookup_sb r _ f hf
  unfold sbPreTrees sbTreesWith at hx
  rw [List.flatMap_append, List.mem_append] at hx
  rcases hx with hx | hx
  · rcases List.mem_append.mp ((sbPre_vertex_perm hI h RTree.readoutsKND).subset hx) with hx | hx
    · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
      exact memV k hk.1 x hxt
    · rcases List.mem_append.mp hx with hx | hx
      · unfold Record.sbTx at hx
        rcases (RTree.mem_readouts_substCorner _ _ _ x).mp hx with hx | ⟨-, hx⟩
        · rw [Record.sbParts_vx] at hx
          exact memV _ h.ix_lt x ((sbRerootAt_readouts_perm _ _ _ _ h.rootX).subset hx)
        · obtain ⟨f, hf, hxf⟩ := xgR_rd hx; exact memJI f hf x hxf
      · unfold Record.sbTy at hx
        rcases (RTree.mem_readouts_substCorner _ _ _ x).mp hx with hx | ⟨-, hx⟩
        · rw [Record.sbParts_vy] at hx
          exact memV _ h.iy_lt x ((sbRerootAt_readouts_perm _ _ _ _ h.rootY).subset hx)
        · obtain ⟨f, hf, hxf⟩ := ygR_rd _ _ _ x hx; exact memJI f hf x hxf
  · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    exact List.mem_flatMap.mpr ⟨t, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, (List.mem_filter.mp hs).1, ht⟩),
      hxt⟩

/-- **The readout leaves of the record before the juxtaposition** are the old ones. -/
theorem sbPreMerge_reads_iff (x : ℕ × ℕ × ℕ) :
    x ∈ Record.readoutItems (r.sbPreMerge d ops) ↔ x ∈ r.trees.flatMap RTree.readoutsKND := by
  have hv := sbRr_vread hI h ops
  unfold Record.readoutItems
  rw [sbPreMerge_trees]
  simp only [List.map_append, List.flatMap_append, List.mem_append, List.flatMap_map]
  constructor
  · rintro ((hx | hx) | hx)
    · obtain ⟨v, hvm, hxv⟩ := List.mem_flatMap.mp (hv.subset (show x ∈ (r.sbRrTrees d).flatMap _ from hx))
      exact List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hvm), hxv⟩
    · exfalso
      obtain ⟨v, hvm, hxv⟩ := List.mem_flatMap.mp hx
      rw [(sbNewCross_facts r d).2.2 v hvm] at hxv; simp at hxv
    · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨t, List.mem_append_right _ ht, hxt⟩
  · intro hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp ht
      exact .inl (.inl (hv.symm.subset (List.mem_flatMap.mpr ⟨v, hvm, hxt⟩)))
    · exact .inr (List.mem_flatMap.mpr ⟨t, ht, hxt⟩)

/-- The crossings before the normal forms have distinct keys. -/
theorem sbPre_cross_keys : ((r.sbPreTrees d).flatMap RTree.crossT).map Prod.fst |>.Nodup := by
  have hk := (sbPre_keys h hI).1
  have hperm : ∀ u : RTree, u.keys.Perm ((u.crossT.map Prod.fst) ++ (u.readoutsKND.map Prod.fst)) := by
    intro u; refine (RTree.keys_perm u).trans ?_; rw [RTree.crossData_eq_crossT]
  have hp := (flatMap_perm_of hperm (r.sbPreTrees d)).trans (flatMap_append_perm_of _ _ _)
  have hnd := (List.nodup_append.mp (hp.nodup_iff.mp hk)).1
  rwa [List.map_flatMap]

omit hI h in
theorem mem_crossingItems_iff_sb (s : Record) (κ p : ℕ) :
    (κ, p) ∈ Record.crossingItems s ↔ ∃ v, (κ, p, v) ∈ s.trees.flatMap RTree.crossT := by
  unfold Record.crossingItems
  simp only [List.mem_flatMap, RTree.crossingsKN_eq, RTree.crossData_eq_crossT, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, c, hc, e₁, e₂⟩; exact ⟨c.2.2, t, ht, by subst e₁ e₂; exact hc⟩
  · rintro ⟨v, t, ht, hc⟩; exact ⟨t, ht, _, hc, rfl, rfl⟩

omit hI h in
theorem mem_crossingInvs_iff_sb (s : Record) (κ : ℕ) (v : Bool) :
    (κ, v) ∈ Record.crossingInvs s ↔ ∃ p, (κ, p, v) ∈ s.trees.flatMap RTree.crossT := by
  unfold Record.crossingInvs
  simp only [List.mem_flatMap, RTree.crossingsKI_eq, RTree.crossData_eq_crossT, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨t, ht, c, hc, e₁, e₂⟩; exact ⟨c.2.1, t, ht, by subst e₁ e₂; exact hc⟩
  · rintro ⟨p, t, ht, hc⟩; exact ⟨t, ht, _, hc, rfl, rfl⟩

/-- **A key other than that of a removed crossing keeps its crossings, readout leaves and side letters.** -/
theorem sbPost_sideAgree : ∀ κ, κ ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
    Record.SideAgree (r.sbPreMerge d ops) (r.sbPostMerge d ops) κ := by
  intro κ hκ
  have hpost : ∀ c, c ∈ ((treesState (r.sbPreTrees d) (r.sbS₀ d)).dropKeys (r.sbStubKeysM d)).cross ↔
      c ∈ (r.sbPreTrees d).flatMap RTree.crossT ∧ c.1 ∉ r.sbStubKeysM d := by
    intro c
    unfold NState.dropKeys treesState
    simp [List.mem_filter]
  have both : ∀ p v, (κ, p, v) ∈ ((treesState (r.sbPreTrees d) (r.sbS₀ d)).dropKeys (r.sbStubKeysM d)).cross ↔
      (κ, p, v) ∈ (r.sbPreMerge d ops).trees.flatMap RTree.crossT := by
    intro p v
    rw [hpost, sbPreMerge_cross_iff hI h ops, ← sbPre_cross_iff hI h]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', hκ⟩⟩
  refine ⟨rfl, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
  · unfold sbPostMerge
    rw [Record.withState_cross, mem_crossingItems_iff_sb]
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨c, hc, e₁, e₂⟩; exact ⟨c.2.2, (both _ _).mp (by subst e₁ e₂; exact hc)⟩
    · rintro ⟨v, hv⟩; exact ⟨_, (both p v).mpr hv, rfl, rfl⟩
  · unfold sbPostMerge
    rw [Record.withState_reads, sbPreMerge_reads_iff hI h ops]
    show (κ, p, d') ∈ (r.sbPreTrees d).flatMap RTree.readoutsKND ↔ _
    exact sbPre_reads_iff hI h _
  · unfold Record.sideDual
    have hl : (Record.crossingInvs (r.sbPostMerge d ops)).lookup κ =
        (Record.crossingInvs (r.sbPreMerge d ops)).lookup κ := by
      unfold sbPostMerge
      rw [Record.withState_invs]
      refine lookup_congr_sb (fun v => ?_) (fun v w hv hw => ?_)
      · rw [mem_crossingInvs_iff_sb]
        simp only [List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨c, hc, e₁, e₂⟩; exact ⟨c.2.1, (both _ _).mp (by subst e₁ e₂; exact hc)⟩
        · rintro ⟨p, hp⟩; exact ⟨_, (both p v).mpr hp, rfl, rfl⟩
      · obtain ⟨c, hc, e₁⟩ := List.mem_map.mp hv
        obtain ⟨c', hc', e₂⟩ := List.mem_map.mp hw
        simp only [Prod.mk.injEq] at e₁ e₂
        have hc₀ := ((hpost c).mp hc).1
        have hc₀' := ((hpost c').mp hc').1
        have := eq_of_mem_of_fst_nodup (sbPre_cross_keys hI h) hc₀ hc₀' (e₁.1.trans e₂.1.symm)
        rw [← e₁.2, ← e₂.2, this]
    rw [hl]

end Record

end SymPlGH.Paper.Section14Record
