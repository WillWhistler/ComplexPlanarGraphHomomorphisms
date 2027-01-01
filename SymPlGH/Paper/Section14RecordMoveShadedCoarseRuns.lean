module

public import SymPlGH.Paper.Section14RecordMoveShadedLetters

/-!
# The runs of the grafted trees after the normal forms (proof of Lemma 14.23, `Boxes`)

On a run of the contour of a grafted tree of the shaded bigon between two corners, the strings of the merged reading
of its items without the removed crossings are the strings, after the move, of what the normal forms make of the run
without the removed crossings (`Record.sb_x_run_words`, `Record.sb_y_run_words`): both are the letters of the same
legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem wordOf_append {ws more : WordProgram} (inv : Bool) {it : RItem} (h : it.node < ws.length) :
    wordOf (ws ++ more) inv it = wordOf ws inv it := by
  unfold wordOf
  rcases it with ⟨k, _ | _ | _, n⟩ <;> simp only [crossWord_append' h, WordProgram.word_append _ _ h]

theorem mem_ritems_of_citems {t : RTree} {it : RItem} (h : Sum.inl it ∈ t.citems) : it ∈ t.ritems := by
  rw [RTree.ritems_eq]; exact List.mem_filterMap.mpr ⟨_, h, rfl⟩

theorem applyAll_of_free {s : List NormStep} {l : List RItem} (h : ∀ it ∈ l, ∀ x ∈ s, it.key ∉ x.reads) :
    NormStep.applyAll s l = l := by
  rw [NormStep.applyAll_eq_flatMap, List.flatMap_congr (g := fun it => [it]) fun it hit =>
    NormStep.applyAll_free s it fun x hx => NormStep.not_touches (h it hit x hx)]
  simp

theorem Coarsens.flatten_eq {a b : List Word} (h : Coarsens a b) : a.flatten = b.flatten := by
  obtain ⟨B, rfl, rfl⟩ := h
  rw [List.flatten_flatten]

/-- **A coarsening of a run, read through letters of the legs, merges the strings in neighbouring blocks.** -/
theorem coarsens_of_icoarse {steps : List NormStep} {ws ws' : WordProgram} {nm nm' : Naming} {ltr : ℕ → Letter}
    {V W : RItem → Word} : ∀ (bs : List (List (RItem ⊕ ℕ) × (RItem ⊕ ℕ))) (G G' : List RItem),
    G.map Sum.inl = (bs.map Prod.fst).flatten → G'.map Sum.inl = bs.map Prod.snd →
    (∀ b ∈ bs, NBlock steps ws nm ws' nm' b.1 b.2) → (∀ it ∈ G, (it.legs ws nm).map ltr = V it) →
    (∀ it ∈ G', (it.legs ws' nm').map ltr = W it) → Coarsens (G.map V) (G'.map W)
  | [], G, G', h₁, h₂, _, _, _ => by
    have e₁ : G = [] := by simpa using h₁
    have e₂ : G' = [] := by simpa using h₂
    subst e₁ e₂; exact Coarsens.nil
  | b :: bs, G, G', h₁, h₂, hb, hV, hW => by
    simp only [List.map_cons, List.flatten_cons] at h₁ h₂
    obtain ⟨G₁, G₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp h₁
    obtain ⟨x, G'₂, rfl, ex, e'₂⟩ : ∃ x G'₂, G' = x :: G'₂ ∧ Sum.inl x = b.2 ∧ G'₂.map Sum.inl = bs.map Prod.snd := by
      cases G' with
      | nil => simp at h₂
      | cons x G'₂ => simp only [List.map_cons, List.cons.injEq] at h₂; exact ⟨x, G'₂, rfl, h₂.1, h₂.2⟩
    have hb₀ := hb b List.mem_cons_self
    have hlegs := hb₀.legs
    rw [← e₁, ← ex] at hlegs
    have hl : readingLegs ws nm G₁ = x.legs ws' nm' := by
      have e : ∀ (w : WordProgram) (n : Naming) (l : List RItem),
          (l.map Sum.inl).flatMap (cexp w n) = (readingLegs w n l).map (Sum.inl : ℕ → ℕ ⊕ ℕ) := by
        intro w n l; simp [readingLegs, List.flatMap_map, cexp, List.map_flatMap]
      rw [e] at hlegs
      simp only [cexp] at hlegs
      exact List.map_injective_iff.mpr Sum.inl_injective hlegs
    have hw : (G₁.map V).flatten = W x := by
      rw [← hW x List.mem_cons_self, ← hl, readingLegs, List.map_flatMap, List.flatMap_def]
      congr 1
      exact List.map_congr_left fun it hit => (hV it (List.mem_append_left _ hit)).symm
    have ih := coarsens_of_icoarse bs G₂ G'₂ e₂ e'₂ (fun b' h => hb b' (List.mem_cons_of_mem _ h))
      (fun it hit => hV it (List.mem_append_right _ hit)) (fun it hit => hW it (List.mem_cons_of_mem _ hit))
    have := (Coarsens.single (G₁.map V)).append ih
    rw [hw] at this
    simpa using this

/-! ## The trees of the normal forms among the trees after the move -/

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

omit hI in
theorem sb_rtrees_ix : ∃ i, ∃ hi : i < (r.sb d).rtrees.length, (r.sb d).rtrees[i] = (r.sbParts d).nx.1 := by
  have hl : (r.sb d).vertexTrees.length = r.vertexTrees.length := Record.sb_vertexTrees_length r d
  have hix : (r.sbParts d).ix < (r.sb d).vertexTrees.length := hl ▸ h.ix_lt
  refine ⟨(r.sbParts d).ix, by unfold Record.rtrees; simp; omega, ?_⟩
  unfold Record.rtrees
  rw [List.getElem_append_left (by simpa using hix), List.getElem_map]
  simp only [Record.sb_vertexTrees, List.getElem_map]
  rw [List.getElem_set_ne (Ne.symm h.ix_ne), List.getElem_set_self]

omit hI in
theorem sb_rtrees_iy : ∃ i, ∃ hi : i < (r.sb d).rtrees.length, (r.sb d).rtrees[i] = (r.sbParts d).ny.1 := by
  have hl : (r.sb d).vertexTrees.length = r.vertexTrees.length := Record.sb_vertexTrees_length r d
  have hiy : (r.sbParts d).iy < (r.sb d).vertexTrees.length := hl ▸ h.iy_lt
  refine ⟨(r.sbParts d).iy, by unfold Record.rtrees; simp; omega, ?_⟩
  unfold Record.rtrees
  rw [List.getElem_append_left (by simpa using hiy), List.getElem_map]
  simp only [Record.sb_vertexTrees, List.getElem_map]
  rw [List.getElem_set_self]

/-- The passage after the move of a key of a tree of the record after the move is its passage in that tree. -/
theorem sb_passage {t : RTree} {i : ℕ} (hi : i < (r.sb d).rtrees.length) (ht : (r.sb d).rtrees[i] = t) {κ : ℕ}
    (hκ : κ ∈ t.keys) : ((r.sb d).rtrees.map (RTree.invOf κ)).reduceOption.headD false = (t.invOf κ).getD false := by
  have hnd := sb_keysNodup hI h
  subst ht
  rw [reduceOption_headD_of_unique false _ i (by simpa using hi)]
  · simp
  · intro j hj hne
    simp only [List.getElem_map]
    exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hκ)

/-- **The legs of an item of the normal form at `x` read its string after the move.** -/
theorem sb_nx_post {it : RItem} (hit : it ∈ (r.sbParts d).nx.1.ritems) :
    (it.legs (r.sbParts d).nx.2.1.1 (normNaming (r.sbParts d).nx.2.2 pairNaming)).map (r.sbLetters d) =
      (r.sb d).itemWord it := by
  obtain ⟨i, hi, ht⟩ := sb_rtrees_ix d h
  have hnd := sb_keysNodup hI h
  have hndt : (r.sbParts d).nx.1.keys.Nodup := by
    have := (List.nodup_flatMap.mp hnd).1 _ (List.getElem_mem hi); rwa [ht] at this
  have hf := Record.sb_pre_x hI d
  obtain ⟨-, hb', -, -, -⟩ := RTree.norm_spec shadedKit₀ false (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (Record.sb_sLL_spec hI d).2.1 hf.1
    hf.2.1 hf.2.2
  obtain ⟨hk, hn⟩ := RTree.mem_ritems _ hb' it hit
  rw [RTree.ritems_letters (r.sbLetters d) _ hndt (sb_nx_letters hI d h) it hit, Record.itemWord_eq,
    sb_passage hI d h hi ht hk]
  obtain ⟨more, hmore⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  rw [sb_program, hmore]
  exact (wordOf_append (ws := (r.sbParts d).nx.2.1.1) _ hn).symm

/-- **The legs of an item of the normal form at `y` read its string after the move.** -/
theorem sb_ny_post {it : RItem} (hit : it ∈ (r.sbParts d).ny.1.ritems) :
    (it.legs (r.sbParts d).ny.2.1.1 (normNaming (r.sbParts d).ny.2.2 (normNaming (r.sbParts d).nx.2.2 pairNaming))).map
      (r.sbLetters d) = (r.sb d).itemWord it := by
  obtain ⟨i, hi, ht⟩ := sb_rtrees_iy d h
  have hnd := sb_keysNodup hI h
  have hndt : (r.sbParts d).ny.1.keys.Nodup := by
    have := (List.nodup_flatMap.mp hnd).1 _ (List.getElem_mem hi); rwa [ht] at this
  have hf := Record.sb_pre_y hI d
  obtain ⟨-, hb', -, -, -⟩ := RTree.norm_spec shadedKit₀ false (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1
    (Record.sb_norm_x hI d shadedKit₀ false).backward hf.1 hf.2.1 hf.2.2
  obtain ⟨hk, hn⟩ := RTree.mem_ritems _ hb' it hit
  rw [RTree.ritems_letters (r.sbLetters d) _ hndt (sb_ny_letters hI d h) it hit, Record.itemWord_eq,
    sb_passage hI d h hi ht hk, sb_program]

/-! ## The runs -/

/-- The keys of the grafted tree of `y` lie below the first fresh key of the normal forms. -/
theorem sb_y_keys_lt : ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys, κ < (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
  intro κ hκ
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  have lt : ∀ y, y ∈ (r.sbY d).keys ∨ y ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → y < r.sbKeyBound := by
    intro y hy
    refine hlt y ?_
    simp only [List.mem_append]
    tauto
  rcases (sb_pre_y_keys hI h).2 κ hκ with h₁ | h₁ | h₁ | h₁
  · have := lt κ (.inl h₁); omega
  · have := lt _ (.inl h₁.2); omega
  · omega
  · have := lt κ (.inr h₁); omega

omit hI h in
/-- The removed crossings. -/
abbrev sbStubKeys (r : Record) (d : ℕ) : List ℕ := (NormStep.stubs (r.sbParts d).steps).map Prod.fst

omit hI h in
theorem mem_ritems_of_delim {c₁ c₂ : Option ℕ} {G : List RItem} {t : RTree} (hG : Delim c₁ c₂ G t.citems) :
    ∀ it ∈ G, it ∈ t.ritems := by
  obtain ⟨CA, CB, e, -, -⟩ := hG
  intro it hit
  refine mem_ritems_of_citems ?_
  rw [e]; simp [hit]

/-- **A run of the grafted tree of `x`, after the move** (proof of Lemma 14.23, `Boxes`): the strings of the merged
reading of its items without the removed crossings are the strings after the move of what the normal forms make of
it without the removed crossings. -/
theorem sb_x_run_words {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems) :
    (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap (r.sbV d) =
      ((NormStep.applyAll (r.sbParts d).steps G).filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap
        (r.sb d).itemWord := by
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (Record.sb_sLL_spec hI d).2.1 hf.1 hf.2.1 hf.2.2
    (sb_pre_x_keys hI h).1 pairNaming hG
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  -- the keys after the normal form
  obtain ⟨nxk, -⟩ := RTree.norm_keys_sub (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length))
  have hnxe : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) = (r.sbParts d).nx := rfl
  rw [hnxe] at hIC hmem nxk
  set G' := NormStep.applyAll (r.sbParts d).nx.2.2 G with hG'
  have hG'k : ∀ it ∈ G', it.key ∈ (r.sbParts d).nx.1.keys := fun it hit =>
    RTree.key_mem_of_ritems_norm _ it (mem_ritems_of_citems (hmem it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst)) := by
    refine List.filter_congr fun it hit => ?_
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (hGk it hit) _ (RTree.mem_deadCross_keys hm) rfl
    simp [hdead, hy]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append]
    refine applyAll_of_free fun it hit x hx hr => ?_
    have hk := hG'k it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
    · rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ h₁ rfl
      · have := hylt _ h₁; omega
    · rcases nxk it.key hk with h₂ | h₂
      · have := hf.2.1 _ h₂
        have : (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ≤ (r.sbParts d).nx.2.1.2 := (Record.sb_norm_x hI d shadedKit₀ false).keys
        omega
      · exact absurd h₁ (by show ¬ (r.sbParts d).nx.2.1.2 ≤ it.key; omega)
  have e3 : G'.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = G' := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hk := hG'k it hit
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      rcases RTree.norm_keys_live (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (sb_pre_x_keys hI h).1 it.key hk with h₁ | h₁
      · exact h₁
      · intro hm; have := hf.2.1 _ (RTree.mem_deadCross_keys hm); simp at h₁; omega
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      intro hm
      have hm' := RTree.mem_deadCross_keys hm
      rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ hm' rfl
      · have := hylt _ hm'; simp at h₂; omega
    simp [hdead, hx, hy]
  rw [e1, e2, e3]
  -- the letters of the legs
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  have l1 : (G.filter fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst)).flatMap (r.sbV d) =
      (readingLegs (r.sbParts d).sLL.2 pairNaming
        (G.filter fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst))).map (r.sbLetters d) := by
    rw [readingLegs, List.map_flatMap]
    refine List.flatMap_congr fun it hit => ?_
    have hit' := hGi it (List.mem_filter.mp hit).1
    have hn := (RTree.mem_ritems _ hf.1 it hit').2
    refine (sb_pre_legs hI d h (List.mem_append_left _ hit') ?_).symm
    rw [hmore, WordProgram.word_append _ _ hn]
  have l2 : G'.flatMap (r.sb d).itemWord =
      (readingLegs (r.sbParts d).nx.2.1.1 (normNaming (r.sbParts d).nx.2.2 pairNaming) G').map (r.sbLetters d) := by
    rw [readingLegs, List.map_flatMap]
    exact List.flatMap_congr fun it hit => (sb_nx_post hI d h (mem_ritems_of_citems (hmem it hit))).symm
  rw [l1, l2, hIC.eq.2]

theorem sb_x_run_coarse {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems) :
    Coarsens ((G.filter fun it => decide (it.key ∉ r.sbStubKeys d)).map (r.sbV d))
      (((NormStep.applyAll (r.sbParts d).steps G).filter fun it => decide (it.key ∉ r.sbStubKeys d)).map
        (r.sb d).itemWord) := by
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (Record.sb_sLL_spec hI d).2.1 hf.1 hf.2.1 hf.2.2
    (sb_pre_x_keys hI h).1 pairNaming hG
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  -- the keys after the normal form
  obtain ⟨nxk, -⟩ := RTree.norm_keys_sub (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length))
  have hnxe : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) = (r.sbParts d).nx := rfl
  rw [hnxe] at hIC hmem nxk
  set G' := NormStep.applyAll (r.sbParts d).nx.2.2 G with hG'
  have hG'k : ∀ it ∈ G', it.key ∈ (r.sbParts d).nx.1.keys := fun it hit =>
    RTree.key_mem_of_ritems_norm _ it (mem_ritems_of_citems (hmem it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst)) := by
    refine List.filter_congr fun it hit => ?_
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (hGk it hit) _ (RTree.mem_deadCross_keys hm) rfl
    simp [hdead, hy]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append]
    refine applyAll_of_free fun it hit x hx hr => ?_
    have hk := hG'k it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
    · rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ h₁ rfl
      · have := hylt _ h₁; omega
    · rcases nxk it.key hk with h₂ | h₂
      · have := hf.2.1 _ h₂
        have : (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ≤ (r.sbParts d).nx.2.1.2 := (Record.sb_norm_x hI d shadedKit₀ false).keys
        omega
      · exact absurd h₁ (by show ¬ (r.sbParts d).nx.2.1.2 ≤ it.key; omega)
  have e3 : G'.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = G' := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hk := hG'k it hit
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      rcases RTree.norm_keys_live (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (sb_pre_x_keys hI h).1 it.key hk with h₁ | h₁
      · exact h₁
      · intro hm; have := hf.2.1 _ (RTree.mem_deadCross_keys hm); simp at h₁; omega
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      intro hm
      have hm' := RTree.mem_deadCross_keys hm
      rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ hm' rfl
      · have := hylt _ hm'; simp at h₂; omega
    simp [hdead, hx, hy]
  rw [e1, e2, e3]
  -- the letters of the legs
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  obtain ⟨bs, h₁, h₂, hb⟩ := hIC
  refine coarsens_of_icoarse bs _ _ h₁ h₂ hb (fun it hit => ?_)
    (fun it hit => sb_nx_post hI d h (mem_ritems_of_citems (hmem it hit)))
  have hit' := hGi it (List.mem_filter.mp hit).1
  have hn := (RTree.mem_ritems _ hf.1 it hit').2
  refine (sb_pre_legs hI d h (List.mem_append_left _ hit') ?_)
  rw [hmore, WordProgram.word_append _ _ hn]

/-- **A run of the grafted tree of `y`, after the move** (proof of Lemma 14.23, `Boxes`). -/
theorem sb_y_run_words {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems) :
    (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap (r.sbV d) =
      ((NormStep.applyAll (r.sbParts d).steps G).filter fun it => decide (it.key ∉ r.sbStubKeys d)).flatMap
        (r.sb d).itemWord := by
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 hokx.backward hfy.1 hfy.2.1
    hfy.2.2 (sb_pre_y_keys hI h).1 (normNaming (r.sbParts d).nx.2.2 pairNaming) hG
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  obtain ⟨nyk, -⟩ := RTree.norm_keys_sub (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1
  have hnye : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 = (r.sbParts d).ny := rfl
  rw [hnye] at hIC hmem nyk
  set G' := NormStep.applyAll (r.sbParts d).ny.2.2 G with hG'
  have hG'k : ∀ it ∈ G', it.key ∈ (r.sbParts d).ny.1.keys := fun it hit =>
    RTree.key_mem_of_ritems_norm _ it (mem_ritems_of_citems (hmem it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst)) := by
    refine List.filter_congr fun it hit => ?_
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (RTree.mem_deadCross_keys hm) _ (hGk it hit) rfl
    simp [hdead, hx]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append, applyAll_of_free (s := (r.sbParts d).nx.2.2) fun it hit x hx hr => ?_]
    have hk := hGk it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with
      h₁ | h₁
    · exact hknd.2.2 _ h₁ _ hk rfl
    · have := hylt _ hk; simp at h₁; omega
  have e3 : G'.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = G' := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hk := hG'k it hit
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      rcases RTree.norm_keys_live (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 it.key hk with h₁ | h₁
      · exact h₁
      · intro hm; have := hylt _ (RTree.mem_deadCross_keys hm); have := hokx.keys; omega
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      intro hm
      have hm' := RTree.mem_deadCross_keys hm
      rcases nyk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ hm' _ h₂ rfl
      · have := hf.2.1 _ hm'; have := hokx.keys; omega
    simp [hdead, hx, hy]
  rw [e1, e2, e3]
  obtain ⟨more, hmore⟩ := Record.sb_program_grow_nx hI d
  have l1 : (G.filter fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst)).flatMap (r.sbV d) =
      (readingLegs (r.sbParts d).nx.2.1.1 (normNaming (r.sbParts d).nx.2.2 pairNaming)
        (G.filter fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst))).map (r.sbLetters d) := by
    rw [readingLegs, List.map_flatMap]
    refine List.flatMap_congr fun it hit => ?_
    have hit' := hGi it (List.mem_filter.mp hit).1
    have hn := (RTree.mem_ritems _ hfy.1 it hit').2
    rw [RItem.legs_congr (ws' := (r.sbParts d).nx.2.1.1) (ws := (r.sbParts d).nx.2.1.1) (nm := pairNaming) it
      (hokx.naming pairNaming it.key (.inl (hylt _ (RTree.key_mem_of_ritems_norm _ it hit')))) rfl]
    refine (sb_pre_legs hI d h (List.mem_append_right _ hit') ?_).symm
    rw [hmore, WordProgram.word_append _ _ hn]
  have l2 : G'.flatMap (r.sb d).itemWord =
      (readingLegs (r.sbParts d).ny.2.1.1 (normNaming (r.sbParts d).ny.2.2 (normNaming (r.sbParts d).nx.2.2 pairNaming))
        G').map (r.sbLetters d) := by
    rw [readingLegs, List.map_flatMap]
    exact List.flatMap_congr fun it hit => (sb_ny_post hI d h (mem_ritems_of_citems (hmem it hit))).symm
  rw [l1, l2, hIC.eq.2]

theorem sb_y_run_coarse {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems) :
    Coarsens ((G.filter fun it => decide (it.key ∉ r.sbStubKeys d)).map (r.sbV d))
      (((NormStep.applyAll (r.sbParts d).steps G).filter fun it => decide (it.key ∉ r.sbStubKeys d)).map
        (r.sb d).itemWord) := by
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 hokx.backward hfy.1 hfy.2.1
    hfy.2.2 (sb_pre_y_keys hI h).1 (normNaming (r.sbParts d).nx.2.2 pairNaming) hG
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  obtain ⟨nyk, -⟩ := RTree.norm_keys_sub (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1
  have hnye : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 = (r.sbParts d).ny := rfl
  rw [hnye] at hIC hmem nyk
  set G' := NormStep.applyAll (r.sbParts d).ny.2.2 G with hG'
  have hG'k : ∀ it ∈ G', it.key ∈ (r.sbParts d).ny.1.keys := fun it hit =>
    RTree.key_mem_of_ritems_norm _ it (mem_ritems_of_citems (hmem it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst)) := by
    refine List.filter_congr fun it hit => ?_
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (RTree.mem_deadCross_keys hm) _ (hGk it hit) rfl
    simp [hdead, hx]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append, applyAll_of_free (s := (r.sbParts d).nx.2.2) fun it hit x hx hr => ?_]
    have hk := hGk it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with
      h₁ | h₁
    · exact hknd.2.2 _ h₁ _ hk rfl
    · have := hylt _ hk; simp at h₁; omega
  have e3 : G'.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = G' := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hk := hG'k it hit
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      rcases RTree.norm_keys_live (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 it.key hk with h₁ | h₁
      · exact h₁
      · intro hm; have := hylt _ (RTree.mem_deadCross_keys hm); have := hokx.keys; omega
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      intro hm
      have hm' := RTree.mem_deadCross_keys hm
      rcases nyk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ hm' _ h₂ rfl
      · have := hf.2.1 _ hm'; have := hokx.keys; omega
    simp [hdead, hx, hy]
  rw [e1, e2, e3]
  obtain ⟨more, hmore⟩ := Record.sb_program_grow_nx hI d
  obtain ⟨bs, h₁, h₂, hb⟩ := hIC
  refine coarsens_of_icoarse bs _ _ h₁ h₂ hb (fun it hit => ?_)
    (fun it hit => sb_ny_post hI d h (mem_ritems_of_citems (hmem it hit)))
  have hit' := hGi it (List.mem_filter.mp hit).1
  have hn := (RTree.mem_ritems _ hfy.1 it hit').2
  rw [RItem.legs_congr (ws' := (r.sbParts d).nx.2.1.1) (ws := (r.sbParts d).nx.2.1.1) (nm := pairNaming) it
    (hokx.naming pairNaming it.key (.inl (hylt _ (RTree.key_mem_of_ritems_norm _ it hit')))) rfl]
  refine (sb_pre_legs hI d h (List.mem_append_right _ hit') ?_)
  rw [hmore, WordProgram.word_append _ _ hn]

/-- What the normal forms make of a run keeps no side of a removed crossing. -/
theorem sb_x_run_clean {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems) :
    (NormStep.applyAll (r.sbParts d).steps G).filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      NormStep.applyAll (r.sbParts d).steps G := by
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (Record.sb_sLL_spec hI d).2.1 hf.1 hf.2.1 hf.2.2
    (sb_pre_x_keys hI h).1 pairNaming hG
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  -- the keys after the normal form
  obtain ⟨nxk, -⟩ := RTree.norm_keys_sub (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length))
  have hnxe : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) = (r.sbParts d).nx := rfl
  rw [hnxe] at hIC hmem nxk
  set G' := NormStep.applyAll (r.sbParts d).nx.2.2 G with hG'
  have hG'k : ∀ it ∈ G', it.key ∈ (r.sbParts d).nx.1.keys := fun it hit =>
    RTree.key_mem_of_ritems_norm _ it (mem_ritems_of_citems (hmem it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst)) := by
    refine List.filter_congr fun it hit => ?_
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (hGk it hit) _ (RTree.mem_deadCross_keys hm) rfl
    simp [hdead, hy]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append]
    refine applyAll_of_free fun it hit x hx hr => ?_
    have hk := hG'k it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
    · rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ h₁ rfl
      · have := hylt _ h₁; omega
    · rcases nxk it.key hk with h₂ | h₂
      · have := hf.2.1 _ h₂
        have : (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ≤ (r.sbParts d).nx.2.1.2 := (Record.sb_norm_x hI d shadedKit₀ false).keys
        omega
      · exact absurd h₁ (by show ¬ (r.sbParts d).nx.2.1.2 ≤ it.key; omega)
  have e3 : G'.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = G' := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hk := hG'k it hit
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      rcases RTree.norm_keys_live (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (sb_pre_x_keys hI h).1 it.key hk with h₁ | h₁
      · exact h₁
      · intro hm; have := hf.2.1 _ (RTree.mem_deadCross_keys hm); simp at h₁; omega
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      intro hm
      have hm' := RTree.mem_deadCross_keys hm
      rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ hm' rfl
      · have := hylt _ hm'; simp at h₂; omega
    simp [hdead, hx, hy]
  rw [e2, e3]

/-- What the normal forms make of a run keeps no side of a removed crossing. -/
theorem sb_y_run_clean {c₁ c₂ : Option ℕ} {G : List RItem} (hG : Delim c₁ c₂ G (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems) :
    (NormStep.applyAll (r.sbParts d).steps G).filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      NormStep.applyAll (r.sbParts d).steps G := by
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 hokx.backward hfy.1 hfy.2.1
    hfy.2.2 (sb_pre_y_keys hI h).1 (normNaming (r.sbParts d).nx.2.2 pairNaming) hG
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  obtain ⟨nyk, -⟩ := RTree.norm_keys_sub (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1
  have hnye : (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 = (r.sbParts d).ny := rfl
  rw [hnye] at hIC hmem nyk
  set G' := NormStep.applyAll (r.sbParts d).ny.2.2 G with hG'
  have hG'k : ∀ it ∈ G', it.key ∈ (r.sbParts d).ny.1.keys := fun it hit =>
    RTree.key_mem_of_ritems_norm _ it (mem_ritems_of_citems (hmem it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst)) := by
    refine List.filter_congr fun it hit => ?_
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (RTree.mem_deadCross_keys hm) _ (hGk it hit) rfl
    simp [hdead, hx]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append, applyAll_of_free (s := (r.sbParts d).nx.2.2) fun it hit x hx hr => ?_]
    have hk := hGk it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)) (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with
      h₁ | h₁
    · exact hknd.2.2 _ h₁ _ hk rfl
    · have := hylt _ hk; simp at h₁; omega
  have e3 : G'.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = G' := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hk := hG'k it hit
    have hy : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      rcases RTree.norm_keys_live (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 it.key hk with h₁ | h₁
      · exact h₁
      · intro hm; have := hylt _ (RTree.mem_deadCross_keys hm); have := hokx.keys; omega
    have hx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      intro hm
      have hm' := RTree.mem_deadCross_keys hm
      rcases nyk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ hm' _ h₂ rfl
      · have := hf.2.1 _ hm'; have := hokx.keys; omega
    simp [hdead, hx, hy]
  rw [e2, e3]


end Record

end SymPlGH.Paper.Section14Record
