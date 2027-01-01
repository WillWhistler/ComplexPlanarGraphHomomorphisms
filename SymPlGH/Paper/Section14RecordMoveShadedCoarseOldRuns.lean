module

public import SymPlGH.Paper.Section14RecordMoveShadedCoarseFace

/-!
# The old runs of the trees of `x` and `y` after the graft (proof of Lemma 14.23, `Boxes`)

A run of the re-rooted tree of `x` that ends or starts at the corner of `P_x` is the run before or after that corner
(`run_before_once`, `run_after_once`). So a run of the old tree of `x` none of whose items stands in those two runs
is, re-keyed, a run of the grafted tree of `x` (`Record.sb_x_old_run`); the same at `y` (`Record.sb_y_old_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem inl_ne_inr_mem {G : List RItem} {c : ℕ} : Sum.inr c ∉ G.map (Sum.inl : RItem → RItem ⊕ ℕ) := by simp

/-- **A run that ends at a corner met once is in the run before it.** -/
theorem run_before_once {c : ℕ} {c₁ c₁' c₂ : Option ℕ} {CA R : List (RItem ⊕ ℕ)} {Le G : List RItem}
    (hL : Sum.inr c ∉ CA ++ Le.map Sum.inl) (hR : Sum.inr c ∉ R) (hCA : LeftEnd c₁ CA)
    (hG : Delim c₁' c₂ G (CA ++ Le.map Sum.inl ++ Sum.inr c :: R)) (hc : c₂ = some c) : ∀ a ∈ G, a ∈ Le := by
  subst hc
  obtain ⟨CA', CB, e, hA, ⟨CB₀, rfl⟩⟩ := hG
  have e' : (CA' ++ G.map Sum.inl) ++ Sum.inr c :: CB₀ = (CA ++ Le.map Sum.inl) ++ Sum.inr c :: R := by
    rw [← e]
  obtain ⟨e₁, -⟩ := split_of_once e' hL hR
  rcases List.append_eq_append_iff.mp e₁ with ⟨Y, h₁, h₂⟩ | ⟨X, h₁, h₂⟩
  · -- the run reaches back into `CA`, which ends at a corner
    have hY : Y = [] := by
      cases Y using List.reverseRecOn with
      | nil => rfl
      | append_singleton Y y =>
        exfalso
        have hy : y ∈ G.map Sum.inl := by rw [h₂]; simp
        obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
        cases c₁ with
        | none =>
          have : CA = [] := hCA
          rw [this] at h₁; simp at h₁
        | some c₀ =>
          obtain ⟨CA₀, hCA₀⟩ := hCA
          rw [hCA₀, ← List.append_assoc] at h₁
          have := congrArg List.getLast? h₁
          simp at this
    subst hY
    intro a ha
    have : (Sum.inl a : RItem ⊕ ℕ) ∈ Le.map Sum.inl := by
      have h₃ : G.map (Sum.inl : RItem → RItem ⊕ ℕ) = Le.map Sum.inl := by simpa using h₂
      rw [← h₃]; simp [ha]
    simpa using this
  · intro a ha
    have : (Sum.inl a : RItem ⊕ ℕ) ∈ Le.map Sum.inl := by rw [h₂]; simp [ha]
    simpa using this

/-- **A run that starts at a corner met once, followed by items to the end, is in those items.** -/
theorem run_after_once {c : ℕ} {c₁' c₂ : Option ℕ} {P : List (RItem ⊕ ℕ)} {Re G : List RItem}
    (hP : Sum.inr c ∉ P) (hG : Delim c₁' c₂ G (P ++ Sum.inr c :: Re.map Sum.inl)) (hc : c₁' = some c) :
    ∀ a ∈ G, a ∈ Re := by
  subst hc
  obtain ⟨CA', CB, e, ⟨CA₀, rfl⟩, hB⟩ := hG
  have e' : CA₀ ++ Sum.inr c :: (G.map Sum.inl ++ CB) = P ++ Sum.inr c :: Re.map Sum.inl := by rw [e]; simp
  obtain ⟨-, e₂⟩ := split_of_once e' hP inl_ne_inr_mem
  intro a ha
  have : (Sum.inl a : RItem ⊕ ℕ) ∈ Re.map Sum.inl := by rw [← e₂]; simp [ha]
  simpa using this

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

/-- **A run of the old tree of `x` away from the graft corner is, re-keyed, a run of the grafted tree**: when the
re-rooted tree reads, around the corner of the graft, the runs `Le` and `Re`, and no item of the run stands in them
after re-keying. -/
theorem sb_x_old_run {c₁ c₂ c₀ : Option ℕ} {G Le Re : List RItem} {CA : List (RItem ⊕ ℕ)}
    (hG : Delim c₁ c₂ G (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.citems)
    (hcn : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames.Nodup)
    (hparts : (r.sbParts d).vx.1.2.citems =
      CA ++ Le.map Sum.inl ++ .inr (r.graph.sbCname (r.graph.sbP d)) :: Re.map Sum.inl)
    (hCA : LeftEnd c₀ CA) (hne : G ≠ [])
    (havoid : ∀ a ∈ G, r.sbRR d a ∉ Le ∧ r.sbRR d a ∉ Re) :
    ∃ c₁' c₂', Delim c₁' c₂' (G.map (r.sbRR d)) (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).citems := by
  set cP := r.graph.sbCname (r.graph.sbP d) with hcP
  set ρ : RItem → RItem := fun a => a.reroot r.sbKeyBound (r.sbParts d).vx.2 with hρ
  have hndt : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys.Nodup := by
    by_cases hi : (r.sbParts d).ix < r.vertexTrees.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (List.nodup_flatMap.mp hI.keysNodup).1 _ (by
        unfold Record.rtrees; exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi)))
    · rw [List.getD_eq_default _ _ (by omega)]; simp [RTree.keys, RForest.keys]
  -- the run in the re-rooted tree
  obtain ⟨c₁', c₂', hG'⟩ : ∃ c₁' c₂', Delim c₁' c₂' (G.map ρ) (r.sbParts d).vx.1.2.citems := by
    have hvdef : (r.sbParts d).vx = sbRerootAt r.graph r.sbKeyBound
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) :=
      rfl
    simp only [hρ, hvdef]
    unfold sbRerootAt
    split
    · next hroot =>
      refine ⟨c₁, c₂, ?_⟩
      have : G.map (fun a => a.reroot r.sbKeyBound []) = G := by
        conv_rhs => rw [← List.map_id G]
        exact List.map_congr_left fun a _ => RItem.reroot_of_not_mem (by simp)
      simpa [this] using hG
    · next hroot =>
      exact ⟨_, _, Delim.rerootIn r.sbKeyBound _ _ _ (h.rootX hroot) hndt hcn hG⟩
  -- the corner of the graft, met once
  have hnCA : Sum.inr cP ∉ CA := fun hm => by
    have h2 := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩ :
      cP ∈ CA.filterMap fun x => x.getRight?)
    have h3 := h.cornerP
    rw [← RTree.citems_corners, hparts, ← hcP] at h3
    simp [List.filterMap_append, List.count_append, List.count_cons] at h3
    omega
  have hL : Sum.inr cP ∉ CA ++ Le.map Sum.inl := by simp [hnCA]
  have hR : Sum.inr cP ∉ Re.map (Sum.inl : RItem → RItem ⊕ ℕ) := by simp
  have hrr' : ∀ a ∈ G, r.sbRR d a = ρ a := by
    intro a ha
    obtain ⟨hnd, -⟩ := sb_old_parts hI h
    have hka : a.key ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys :=
      RTree.key_mem_of_ritems_norm _ a (mem_ritems_of_delim hG a ha)
    have path : ∀ (w : ℕ × RTree) (r' κ : ℕ), κ ∈ (sbRerootAt r.graph r.sbKeyBound w r').2 → κ ∈ w.2.keys := by
      intro w r' κ hκ
      unfold sbRerootAt at hκ
      split at hκ
      · simp at hκ
      · exact RTree.sbPathKeys_keys _ _ κ hκ
    have hc := List.nodup_iff_count_le_one.mp hnd a.key
    simp only [List.count_append] at hc
    unfold Record.sbRR
    rw [RItem.reroot_of_not_mem (keys := (r.sbParts d).vy.2) fun hm => by
      have h₁ := List.count_pos_iff.mpr (show a.key ∈ (r.sbY d).keys from path _ _ _ hm)
      have h₂ := List.count_pos_iff.mpr (show a.key ∈ (r.sbX d).keys from hka)
      omega]
  have hrr : G.map (r.sbRR d) = G.map ρ := List.map_congr_left hrr'
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
  have h₂ : c₂' ≠ some cP := fun hc => by
    rw [hparts] at hG'
    exact (havoid g hg).1 (hrr' g hg ▸ run_before_once hL hR hCA hG' hc _ (List.mem_map_of_mem hg))
  have h₁ : c₁' ≠ some cP := fun hc => by
    rw [hparts, List.append_assoc] at hG'
    exact (havoid g hg).2 (hrr' g hg ▸ run_after_once (P := CA ++ Le.map Sum.inl) hL (by simpa using hG') hc _
      (List.mem_map_of_mem hg))
  have hsub := hG'.subst cP (r.sbParts d).xg.citems h₁ h₂
  rw [← RTree.citems_sbSubstCorner] at hsub
  refine ⟨c₁', c₂', ?_⟩
  rw [hrr]; exact hsub

/-- **A run of the old tree of `y` away from the graft corner is, re-keyed, a run of the grafted tree**: when the
re-rooted tree reads, around the corner of the graft, the runs `Le` and `Re`, and no item of the run stands in them
after re-keying. -/
theorem sb_y_old_run {c₁ c₂ c₀ : Option ℕ} {G Le Re : List RItem} {CA : List (RItem ⊕ ℕ)}
    (hG : Delim c₁ c₂ G (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.citems)
    (hcn : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames.Nodup)
    (hparts : (r.sbParts d).vy.1.2.citems =
      CA ++ Le.map Sum.inl ++ .inr (r.graph.sbCname (r.graph.sbQ d)) :: Re.map Sum.inl)
    (hCA : LeftEnd c₀ CA) (hne : G ≠ [])
    (havoid : ∀ a ∈ G, r.sbRR d a ∉ Le ∧ r.sbRR d a ∉ Re) :
    ∃ c₁' c₂', Delim c₁' c₂' (G.map (r.sbRR d)) (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).citems := by
  set cP := r.graph.sbCname (r.graph.sbQ d) with hcP
  set ρ : RItem → RItem := fun a => a.reroot r.sbKeyBound (r.sbParts d).vy.2 with hρ
  have hndt : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys.Nodup := by
    by_cases hi : (r.sbParts d).iy < r.vertexTrees.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact (List.nodup_flatMap.mp hI.keysNodup).1 _ (by
        unfold Record.rtrees; exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi)))
    · rw [List.getD_eq_default _ _ (by omega)]; simp [RTree.keys, RForest.keys]
  -- the run in the re-rooted tree
  obtain ⟨c₁', c₂', hG'⟩ : ∃ c₁' c₂', Delim c₁' c₂' (G.map ρ) (r.sbParts d).vy.1.2.citems := by
    have hvdef : (r.sbParts d).vy = sbRerootAt r.graph r.sbKeyBound
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) :=
      rfl
    simp only [hρ, hvdef]
    unfold sbRerootAt
    split
    · next hroot =>
      refine ⟨c₁, c₂, ?_⟩
      have : G.map (fun a => a.reroot r.sbKeyBound []) = G := by
        conv_rhs => rw [← List.map_id G]
        exact List.map_congr_left fun a _ => RItem.reroot_of_not_mem (by simp)
      simpa [this] using hG
    · next hroot =>
      exact ⟨_, _, Delim.rerootIn r.sbKeyBound _ _ _ (h.rootY hroot) hndt hcn hG⟩
  -- the corner of the graft, met once
  have hnCA : Sum.inr cP ∉ CA := fun hm => by
    have h2 := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩ :
      cP ∈ CA.filterMap fun x => x.getRight?)
    have h3 := h.cornerQ
    rw [← RTree.citems_corners, hparts, ← hcP] at h3
    simp [List.filterMap_append, List.count_append, List.count_cons] at h3
    omega
  have hL : Sum.inr cP ∉ CA ++ Le.map Sum.inl := by simp [hnCA]
  have hR : Sum.inr cP ∉ Re.map (Sum.inl : RItem → RItem ⊕ ℕ) := by simp
  have hrr' : ∀ a ∈ G, r.sbRR d a = ρ a := by
    intro a ha
    obtain ⟨hnd, -⟩ := sb_old_parts hI h
    have hka : a.key ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys :=
      RTree.key_mem_of_ritems_norm _ a (mem_ritems_of_delim hG a ha)
    have path : ∀ (w : ℕ × RTree) (r' κ : ℕ), κ ∈ (sbRerootAt r.graph r.sbKeyBound w r').2 → κ ∈ w.2.keys := by
      intro w r' κ hκ
      unfold sbRerootAt at hκ
      split at hκ
      · simp at hκ
      · exact RTree.sbPathKeys_keys _ _ κ hκ
    have hc := List.nodup_iff_count_le_one.mp hnd a.key
    simp only [List.count_append] at hc
    have hyk : a.key ∈ (r.sbY d).keys := hka
    have hxlt : ∀ κ ∈ (r.sbParts d).vx.2, κ < r.sbKeyBound := fun κ hκ =>
      (sb_old_parts hI h).2 κ (by
        simp only [List.mem_append]
        exact .inl (.inl (.inl (.inr (show κ ∈ (r.sbX d).keys from path _ _ _ hκ)))))
    unfold Record.sbRR
    rcases RItem.reroot_cases (b := r.sbKeyBound) (r.sbParts d).vy.2 a with e | ek
    · refine RItem.reroot_of_not_mem fun hm => ?_
      rw [e] at hm
      have h₁ := List.count_pos_iff.mpr (show a.key ∈ (r.sbX d).keys from path _ _ _ hm)
      have h₂ := List.count_pos_iff.mpr hyk
      omega
    · refine RItem.reroot_of_not_mem fun hm => ?_
      have := hxlt _ hm
      omega
  have hrr : G.map (r.sbRR d) = G.map ρ := List.map_congr_left hrr'
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil G hne
  have h₂ : c₂' ≠ some cP := fun hc => by
    rw [hparts] at hG'
    exact (havoid g hg).1 (hrr' g hg ▸ run_before_once hL hR hCA hG' hc _ (List.mem_map_of_mem hg))
  have h₁ : c₁' ≠ some cP := fun hc => by
    rw [hparts, List.append_assoc] at hG'
    exact (havoid g hg).2 (hrr' g hg ▸ run_after_once (P := CA ++ Le.map Sum.inl) hL (by simpa using hG') hc _
      (List.mem_map_of_mem hg))
  have hsub := hG'.subst cP (r.sbParts d).yg.citems h₁ h₂
  rw [← RTree.citems_sbSubstCorner] at hsub
  refine ⟨c₁', c₂', ?_⟩
  rw [hrr]; exact hsub

omit h in
/-- **A dart of a face other than `Q_y` and `P_x` has a kept edge.** -/
theorem sb_keep_R (hFS : SBFaceShape r d) (hd : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {w : ℕ} (hw : w ∈ f.1) (hQ : w ≠ r.graph.sbQ d) (hP : w ≠ r.graph.sbP d) :
    ubKeep r.graph d (r.graph.R w) = true := by
  have hwl : w < r.graph.count := hI.facesNodup.2.1 f hf w hw
  have hout := hFS.bigon_out f hf
  rw [ubKeep_iff]
  have back : ∀ x, x < r.graph.count → r.graph.R w = x → w = r.graph.R x := fun x hx e => by
    rw [← e, (hRR w hwl).2]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := back _ hd e
    unfold DartCode.sbQ at hQ; unfold DartCode.sbP DartCode.sbE₂ at hP; unfold DartCode.sbE₁ at hQ hP
    by_cases hs : r.graph.shore.getD d false = true
    · simp only [hs, ↓reduceIte, hFS.FF] at hP; exact hP this
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ this
  · have := back _ hFd e
    unfold DartCode.sbQ at hQ; unfold DartCode.sbP DartCode.sbE₂ at hP; unfold DartCode.sbE₁ at hQ hP
    by_cases hs : r.graph.shore.getD d false = true
    · simp only [hs, ↓reduceIte] at hQ; exact hQ this
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hP; exact hP this
  · have := back _ (hRR d hd).1 e
    rw [(hRR d hd).2] at this
    exact hout.1 (this ▸ hw)
  · have := back _ (hRR _ hFd).1 e
    rw [(hRR _ hFd).2] at this
    exact hout.2 (this ▸ hw)

end Record

end SymPlGH.Paper.Section14Record
