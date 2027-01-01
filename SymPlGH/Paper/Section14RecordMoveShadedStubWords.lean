module

public import SymPlGH.Paper.Section14RecordMoveShadedMergedWords
public import SymPlGH.Paper.Section14RecordMoveShadedFacesDead
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseOK
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeys

/-!
# The removed crossings close against the strings of their sides (proof of Lemma 14.23, `Boxes`, closing)

Every crossing of the grafted trees before their normal forms has, as its passage, the passage that the merged reading
gives its key (`Record.sbInv`): an old crossing its old passage, a crossing re-keyed on a path to a new root the other
passage, a crossing of a graft the inverse passage (`Record.sb_stub_inv`). The removed crossings have distinct keys
(`Record.sb_stub_keys_nodup`). So when their sides stand in blocks in the merged reading before the normal forms, the
two sides of each removed crossing read the string it closes against and its dual (`Record.sb_closesItems`), and the
pipeline of the move keeps its invariants (`sbPipe_words_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Passages of the crossings of a tree -/

mutual
/-- **Every crossing of a tree has the passage `f` gives its key.** -/
def RTree.PassBy (f : ℕ → Bool) : RTree → Prop
  | .equality cs => RForest.PassBy f cs
  | .crossing key _ inv c => f key = inv ∧ RTree.PassBy f c
  | .readout _ _ _ _ => True
  | .corner _ => True

/-- Every crossing of a forest has the passage `f` gives its key. -/
def RForest.PassBy (f : ℕ → Bool) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.PassBy f t ∧ RForest.PassBy f rest
end

mutual
theorem RTree.PassBy.dead {f : ℕ → Bool} : ∀ {t : RTree}, t.PassBy f → ∀ x ∈ t.deadCross, f x.1 = x.2.2
  | .equality cs, h, x, hx => by
    simp only [RTree.PassBy, RTree.deadCross] at h hx
    exact RForest.PassBy.dead h x hx
  | .crossing key p inv c, h, x, hx => by
    simp only [RTree.PassBy] at h
    simp only [RTree.deadCross, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.PassBy.dead h.2 x hx
    · split at hx
      · simp only [List.mem_singleton] at hx
        subst hx
        exact h.1
      · simp at hx
  | .readout _ _ _ _, _, x, hx => by simp [RTree.deadCross] at hx
  | .corner _, _, x, hx => by simp [RTree.deadCross] at hx

theorem RForest.PassBy.dead {f : ℕ → Bool} : ∀ {cs : RForest}, cs.PassBy f → ∀ x ∈ cs.deadCross, f x.1 = x.2.2
  | .nil, _, x, hx => by simp [RForest.deadCross] at hx
  | .cons t rest, h, x, hx => by
    simp only [RForest.PassBy] at h
    simp only [RForest.deadCross, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.PassBy.dead h.1 x hx
    · exact RForest.PassBy.dead h.2 x hx
end

mutual
theorem RTree.PassBy.subst {f : ℕ → Bool} (k : ℕ) {s : RTree} (hs : s.PassBy f) :
    ∀ {t : RTree}, t.PassBy f → (RTree.sbSubstCorner k s t).PassBy f
  | .equality cs, h => by
    simp only [RTree.sbSubstCorner, RTree.PassBy] at h ⊢
    exact RForest.PassBy.subst k hs h
  | .crossing key p inv c, h => by
    simp only [RTree.sbSubstCorner, RTree.PassBy] at h ⊢
    exact ⟨h.1, RTree.PassBy.subst k hs h.2⟩
  | .readout _ _ _ _, _ => by simp [RTree.sbSubstCorner, RTree.PassBy]
  | .corner c, h => by
    simp only [RTree.sbSubstCorner]
    split
    · exact hs
    · exact h

theorem RForest.PassBy.subst {f : ℕ → Bool} (k : ℕ) {s : RTree} (hs : s.PassBy f) :
    ∀ {cs : RForest}, cs.PassBy f → (RForest.sbSubstCorner k s cs).PassBy f
  | .nil, _ => by simp [RForest.sbSubstCorner, RForest.PassBy]
  | .cons t rest, h => by
    simp only [RForest.sbSubstCorner, RForest.PassBy] at h ⊢
    exact ⟨RTree.PassBy.subst k hs h.1, RForest.PassBy.subst k hs h.2⟩
end

theorem RForest.passBy_ofTrees {f : ℕ → Bool} : ∀ l : List RTree, (∀ u ∈ l, u.PassBy f) →
    (RForest.ofTrees l).PassBy f
  | [], _ => by simp [RForest.ofTrees, RForest.PassBy]
  | u :: l, h => by
    simp only [RForest.ofTrees, RForest.PassBy]
    exact ⟨h u List.mem_cons_self, RForest.passBy_ofTrees l fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

theorem RForest.passBy_ofListS {f : ℕ → Bool} : ∀ l : List RTree, (∀ u ∈ l, u.PassBy f) →
    (RForest.ofListS l).PassBy f
  | [], _ => by simp [RForest.ofListS, RForest.PassBy]
  | u :: l, h => by
    simp only [RForest.ofListS, RForest.PassBy]
    exact ⟨h u List.mem_cons_self, RForest.passBy_ofListS l fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

theorem RForest.passBy_trees {f : ℕ → Bool} : ∀ {cs : RForest}, cs.PassBy f → ∀ u ∈ cs.trees, u.PassBy f
  | .nil, _, u, hu => by simp [RForest.trees] at hu
  | .cons t rest, h, u, hu => by
    simp only [RForest.PassBy] at h
    simp only [RForest.trees, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h.1
    · exact RForest.passBy_trees h.2 u hu

mutual
/-- **Re-rooting keeps the passages**, when the re-keyed crossings `b + key` have the other passage. -/
theorem RTree.PassBy.rerootIn {f : ℕ → Bool} (b k : ℕ) : ∀ {t H : RTree}, t.PassBy f →
    t.PassBy (fun κ => !f (b + κ)) → H.PassBy f → (RTree.rerootIn b k t H).PassBy f
  | .equality cs, H, h₁, h₂, hH => by
    simp only [RTree.rerootIn, RTree.PassBy] at h₁ h₂ ⊢
    exact RForest.PassBy.rerootIn b k (pre := []) h₁ h₂ hH (by simp)
  | .crossing key p inv c, H, h₁, h₂, hH => by
    simp only [RTree.rerootIn, RTree.PassBy] at h₁ h₂ ⊢
    refine RTree.PassBy.rerootIn b k h₁.2 h₂.2 ?_
    simp only [RTree.PassBy]
    exact ⟨by rw [← h₂.1]; simp, hH⟩
  | .readout _ _ _ _, H, _, _, hH => by simp only [RTree.rerootIn]; exact hH
  | .corner _, H, _, _, hH => by simp only [RTree.rerootIn]; exact hH

theorem RForest.PassBy.rerootIn {f : ℕ → Bool} (b k : ℕ) : ∀ {cs : RForest} {H : RTree} {pre : List RTree},
    cs.PassBy f → cs.PassBy (fun κ => !f (b + κ)) → H.PassBy f → (∀ u ∈ pre, u.PassBy f) →
    (RForest.rerootIn b k cs H pre).PassBy f
  | .nil, H, pre, _, _, hH, _ => by simp only [RForest.rerootIn]; exact hH
  | .cons t rest, H, pre, h₁, h₂, hH, hp => by
    simp only [RForest.PassBy] at h₁ h₂
    simp only [RForest.rerootIn]
    split
    · refine RTree.PassBy.rerootIn b k h₁.1 h₂.1 ?_
      simp only [RTree.PassBy]
      refine RForest.passBy_ofTrees _ fun u hu => ?_
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
      rcases hu with hu | rfl | hu
      · exact RForest.passBy_trees h₁.2 u hu
      · exact hH
      · exact hp u hu
    · refine RForest.PassBy.rerootIn b k h₁.2 h₂.2 hH fun u hu => ?_
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact h₁.1
      · exact hp u hu
end

mutual
theorem RTree.PassBy.congr {f g : ℕ → Bool} : ∀ {t : RTree}, t.PassBy f → (∀ κ ∈ t.keys, f κ = g κ) → t.PassBy g
  | .equality cs, h, e => by
    simp only [RTree.PassBy, RTree.keys] at h e ⊢
    exact RForest.PassBy.congr h e
  | .crossing key p inv c, h, e => by
    simp only [RTree.PassBy, RTree.keys, List.mem_cons, forall_eq_or_imp] at h e ⊢
    exact ⟨by rw [← e.1]; exact h.1, RTree.PassBy.congr h.2 e.2⟩
  | .readout _ _ _ _, _, _ => by simp [RTree.PassBy]
  | .corner _, _, _ => by simp [RTree.PassBy]

theorem RForest.PassBy.congr {f g : ℕ → Bool} : ∀ {cs : RForest}, cs.PassBy f → (∀ κ ∈ cs.keys, f κ = g κ) →
    cs.PassBy g
  | .nil, _, _ => by simp [RForest.PassBy]
  | .cons t rest, h, e => by
    simp only [RForest.PassBy, RForest.keys, List.mem_append] at h e ⊢
    exact ⟨RTree.PassBy.congr h.1 fun κ hκ => e κ (.inl hκ), RForest.PassBy.congr h.2 fun κ hκ => e κ (.inr hκ)⟩
end

mutual
theorem RTree.passBy_of_invOf {f : ℕ → Bool} : ∀ {t : RTree}, t.keys.Nodup →
    (∀ κ v, t.invOf κ = some v → f κ = v) → t.PassBy f
  | .equality cs, hn, h => by
    simp only [RTree.PassBy, RTree.keys, RTree.invOf] at hn h ⊢
    exact RForest.passBy_of_invOf hn h
  | .crossing key p inv c, hn, h => by
    simp only [RTree.keys, List.nodup_cons] at hn
    simp only [RTree.PassBy]
    refine ⟨h key inv (by simp [RTree.invOf]), RTree.passBy_of_invOf hn.2 fun κ v hv => h κ v ?_⟩
    have hk : κ ∈ c.keys := RTree.crossingKeys_sub_keys _ _ (RTree.invOf_some_mem κ c hv)
    have hne : key ≠ κ := fun e => hn.1 (e ▸ hk)
    simp [RTree.invOf, hne, hv]
  | .readout _ _ _ _, _, _ => by simp [RTree.PassBy]
  | .corner _, _, _ => by simp [RTree.PassBy]

theorem RForest.passBy_of_invOf {f : ℕ → Bool} : ∀ {cs : RForest}, cs.keys.Nodup →
    (∀ κ v, cs.invOf κ = some v → f κ = v) → cs.PassBy f
  | .nil, _, _ => by simp [RForest.PassBy]
  | .cons t rest, hn, h => by
    simp only [RForest.keys, List.nodup_append] at hn
    simp only [RForest.PassBy]
    refine ⟨RTree.passBy_of_invOf hn.1 fun κ v hv => h κ v (by simp [RForest.invOf, hv]),
      RForest.passBy_of_invOf hn.2.1 fun κ v hv => h κ v ?_⟩
    have hk : κ ∈ rest.keys := RForest.crossingKeys_sub_keys _ _ (RForest.invOf_some_mem κ rest hv)
    have ht : t.invOf κ = none := RTree.invOf_none t fun hm => hn.2.2 κ hm κ hk rfl
    simp [RForest.invOf, ht, hv]
end

/-! ## The keys of the removed crossings -/

mutual
theorem RTree.deadCross_subperm : ∀ t : RTree, (t.deadCross.map Prod.fst).Subperm t.keys
  | .equality cs => by
    simp only [RTree.deadCross, RTree.keys]
    exact RForest.deadCross_subperm cs
  | .crossing key p inv c => by
    have ih := RTree.deadCross_subperm c
    simp only [RTree.deadCross, RTree.keys, List.map_append]
    split
    · simp only [List.map_cons, List.map_nil]
      exact (List.perm_append_singleton key (c.deadCross.map Prod.fst)).subperm_right.mpr ((List.subperm_cons key).mpr ih)
    · simp only [List.map_nil, List.append_nil]
      exact ih.trans (List.sublist_cons_self _ _).subperm
  | .readout _ _ _ _ => by simp [RTree.deadCross]
  | .corner _ => by simp [RTree.deadCross]

theorem RForest.deadCross_subperm : ∀ cs : RForest, (cs.deadCross.map Prod.fst).Subperm cs.keys
  | .nil => by simp [RForest.deadCross]
  | .cons t rest => by
    simp only [RForest.deadCross, RForest.keys, List.map_append]
    exact (RTree.deadCross_subperm t).append (RForest.deadCross_subperm rest)
end

/-! ## The passages of the grafts -/

theorem ygR_passBy {f : ℕ → Bool} : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (fs.filter fun g => !g.1).length ≤ keys.length → (∀ κ ∈ keys, f κ = true) → (∀ g ∈ fs, g.2.PassBy f) →
    (ygR fs keys nodes).PassBy f
  | [], _, _, _, _, _ => by simp [ygR, RTree.PassBy, RForest.PassBy]
  | g :: fs, keys, nodes, hlen, hk, hg => by
    by_cases h1 : g.1 = true
    · have e : ygR (g :: fs) keys nodes = .equality (.cons g.2 (.cons (ygR fs keys nodes) .nil)) := by
        simp [ygR, h1]
      rw [e]
      simp only [RTree.PassBy, RForest.PassBy, and_true]
      exact ⟨hg g List.mem_cons_self, ygR_passBy fs keys nodes (by simpa [List.filter_cons, h1] using hlen) hk
        fun u hu => hg u (List.mem_cons_of_mem _ hu)⟩
    · have h1' : g.1 = false := by simpa using h1
      obtain ⟨k, ks, rfl⟩ : ∃ k ks, keys = k :: ks := by
        cases keys with
        | nil => simp [h1'] at hlen
        | cons k ks => exact ⟨k, ks, rfl⟩
      have hlen' : (fs.filter fun g => !g.1).length ≤ ks.length := by
        simp [h1'] at hlen; omega
      have ih := ygR_passBy fs ks nodes.tail hlen' (fun κ hκ => hk κ (List.mem_cons_of_mem _ hκ))
        fun u hu => hg u (List.mem_cons_of_mem _ hu)
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (g :: fs) (k :: ks) nodes = ygR fs ks nodes.tail := by
          simp only [ygR, h1', Bool.false_eq_true, ite_false]; rw [hn]; rfl
        rw [e]; exact ih
      | some p =>
        have e : ygR (g :: fs) (k :: ks) nodes = .crossing k p true (ygR fs ks nodes.tail) := by
          simp only [ygR, h1', Bool.false_eq_true, ite_false]; rw [hn]; rfl
        rw [e]
        simp only [RTree.PassBy]
        exact ⟨hk k List.mem_cons_self, ih⟩

theorem xgR_passBy {f : ℕ → Bool} (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) (hk : f key = true)
    (hg : ∀ g ∈ fs, g.2.PassBy f) : (xgR key p fs).PassBy f := by
  have hF : (RForest.ofListS ((fs.filter fun g => !g.1).map Prod.snd)).PassBy f :=
    RForest.passBy_ofListS _ fun u hu => by
      obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hu
      exact hg g (List.mem_filter.mp hg').1
  cases p with
  | none => simpa [xgR, RTree.PassBy] using hF
  | some p =>
    simp only [xgR, RTree.PassBy]
    exact ⟨hk, hF⟩

/-! ## The passages of the removed crossings -/

namespace Record

/-- The removed crossings: those over subtrees without leaves of the grafted tree of `x`, then of `y`. -/
theorem sb_stubs_dead (r : Record) (d : ℕ) : NormStep.stubs (r.sbParts d).steps =
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross ++
      (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross := by
  unfold SBParts.steps
  rw [stubs_append]
  exact congrArg₂ (· ++ ·) (RTree.stubs_norm _ _) (RTree.stubs_norm _ _)

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The trees of a record have the passages of the record.** -/
theorem passBy_rtrees {t : RTree} (ht : t ∈ r.rtrees) : t.PassBy r.passOf := by
  have hnd := hI.keysNodup
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hndt : (r.rtrees[i]).keys.Nodup := (List.nodup_flatMap.mp hnd).1 _ ht
  refine RTree.passBy_of_invOf hndt fun key b hkb => ?_
  have hk : key ∈ (r.rtrees[i]).keys := RTree.crossingKeys_sub_keys _ _ (RTree.invOf_some_mem key _ hkb)
  unfold Record.passOf
  rw [reduceOption_headD_of_unique false _ i (by simpa using hi)]
  · simp [hkb]
  · intro j hj hne
    simp only [List.getElem_map]
    exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hk)

omit d in
/-- The trees of a record have the passages of the merged reading, and their re-keyed crossings the other one. -/
theorem passBy_sbInv_rtrees {t : RTree} (ht : t ∈ r.rtrees) :
    t.PassBy r.sbInv ∧ t.PassBy (fun κ => !r.sbInv (r.sbKeyBound + κ)) := by
  have h := passBy_rtrees hI ht
  refine ⟨h.congr fun κ hκ => ?_, h.congr fun κ hκ => ?_⟩
  · have := Record.tree_key_lt hI ht hκ
    unfold Record.sbInv
    rw [if_pos this]
  · have := Record.tree_key_lt hI ht hκ
    unfold Record.sbInv
    rw [if_neg (by omega), if_pos (by omega), show r.sbKeyBound + κ - r.sbKeyBound = κ by omega, Bool.not_not]

omit d in
theorem passBy_sbInv_vertex (i : ℕ) :
    (r.vertexTrees.getD i (0, .equality .nil)).2.PassBy r.sbInv ∧
      (r.vertexTrees.getD i (0, .equality .nil)).2.PassBy (fun κ => !r.sbInv (r.sbKeyBound + κ)) := by
  by_cases hi : i < r.vertexTrees.length
  · rw [List.getD_eq_getElem _ _ hi]
    refine passBy_sbInv_rtrees hI ?_
    unfold Record.rtrees
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [RTree.PassBy, RForest.PassBy]

omit hI d in
theorem passBy_rerootAt (v : ℕ × RTree) (hv : v.2.PassBy r.sbInv ∧ v.2.PassBy (fun κ => !r.sbInv (r.sbKeyBound + κ)))
    (r' : ℕ) : (sbRerootAt r.graph r.sbKeyBound v r').1.2.PassBy r.sbInv := by
  unfold sbRerootAt
  split
  · exact hv.1
  · exact RTree.PassBy.rerootIn _ _ hv.1 hv.2 (by simp [RTree.PassBy])

omit hI d in
theorem sbInv_ghost {κ : ℕ} (h : 2 * r.sbKeyBound ≤ κ) : r.sbInv κ = true := by
  unfold Record.sbInv
  rw [if_neg (by omega), if_neg (by omega)]

theorem passBy_hanging : ∀ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, g.2.PassBy r.sbInv := by
  intro g hg
  refine (passBy_sbInv_rtrees hI ?_).1
  rcases List.mem_append.mp hg with h | h
  · exact r.mem_rtrees_of_lookup _ g h
  · exact r.mem_rtrees_of_lookup _ g h

/-- **The crossings of the grafted tree of `x` have the passages of the merged reading.** -/
theorem sb_x_passBy :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).PassBy r.sbInv := by
  refine RTree.PassBy.subst _ ?_ (passBy_rerootAt _ (passBy_sbInv_vertex hI _) _)
  exact xgR_passBy _ _ _ (sbInv_ghost le_rfl) (passBy_hanging hI d)

/-- **The crossings of the grafted tree of `y` have the passages of the merged reading.** -/
theorem sb_y_passBy :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).PassBy r.sbInv := by
  refine RTree.PassBy.subst _ ?_ (passBy_rerootAt _ (passBy_sbInv_vertex hI _) _)
  have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
    have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
    have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
    rw [List.length_map, List.length_range, h']
  refine ygR_passBy _ _ _ hlenL (fun κ hκ => ?_) (passBy_hanging hI d)
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ
  exact sbInv_ghost (by omega)

/-- **Every removed crossing has the passage of the merged reading.** -/
theorem sb_stub_inv : ∀ x ∈ NormStep.stubs (r.sbParts d).steps, r.sbInv x.1 = x.2.2 := by
  rw [sb_stubs_dead]
  intro x hx'
  rcases List.mem_append.mp hx' with h | h
  · exact (sb_x_passBy hI d).dead x h
  · exact (sb_y_passBy hI d).dead x h

variable (h : SBShape r d)
include h

/-- **The keys of the two grafted trees before their normal forms are distinct.** -/
theorem sb_pre_keys_nodup :
    ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys ++
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys).Nodup := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  refine List.nodup_append.mpr ⟨hXn, hYn, fun κ hκ κ' hκ' e => ?_⟩
  subst e
  have hc := List.nodup_iff_count_le_one.mp hnd κ
  have hc' := List.nodup_iff_count_le_one.mp hnd (κ - b)
  simp only [List.count_append] at hc hc'
  have lt : ∀ y, y ∈ (r.sbX d).keys ∨ y ∈ (r.sbY d).keys ∨ y ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      y ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → y < b := by
    intro y hy
    refine hlt y ?_
    simp only [List.mem_append]
    tauto
  rcases hXm κ hκ with h₁ | h₁ | h₁ | h₁ <;> rcases hYm κ hκ' with h₂ | h₂ | h₂ | h₂
  · have := List.count_pos_iff.mpr h₁; have := List.count_pos_iff.mpr h₂; omega
  · have := lt κ (.inl h₁); omega
  · have := lt κ (.inl h₁); omega
  · have := List.count_pos_iff.mpr h₁; have := List.count_pos_iff.mpr h₂; omega
  · have := lt κ (.inr (.inl h₂)); omega
  · have := List.count_pos_iff.mpr h₁.2; have := List.count_pos_iff.mpr h₂.2; omega
  · have := lt _ (.inl h₁.2); omega
  · have := lt κ (.inr (.inr (.inr h₂))); omega
  · have := lt κ (.inr (.inl h₂)); omega
  · have := lt _ (.inr (.inl h₂.2)); omega
  · omega
  · have := lt κ (.inr (.inr (.inr h₂))); omega
  · have := List.count_pos_iff.mpr h₁; have := List.count_pos_iff.mpr h₂; omega
  · have := lt κ (.inr (.inr (.inl h₁))); omega
  · have := lt κ (.inr (.inr (.inl h₁))); omega
  · have := List.count_pos_iff.mpr h₁; have := List.count_pos_iff.mpr h₂; omega

/-- **The removed crossings have distinct keys.** -/
theorem sb_stub_keys_nodup : ((NormStep.stubs (r.sbParts d).steps).map Prod.fst).Nodup := by
  rw [sb_stubs_dead, List.map_append]
  exact subperm_nodup ((RTree.deadCross_subperm _).append (RTree.deadCross_subperm _))
    (sb_pre_keys_nodup hI d h)

end Record

/-! ## The closings from the blocks -/

/-- **The sides of the removed crossings in blocks stand next to each other in turn**, and read, by `V`, the string
each crossing closes against and its dual. -/
theorem sbClosesItems_of_blocks (ws : WordProgram) (V : RItem → Word) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem), (l.map Prod.fst).Nodup →
      (∀ x ∈ l, V (nearI x) = closeWord ws x.2.1 (!x.2.2) ∧
        V (farI x) = WordNode.dualWord (closeWord ws x.2.1 (!x.2.2))) →
      (∀ i (hi : i < l.length), CloseBlock l[i] ((l.take i).map Prod.fst) its) →
      SbClosesItems ws V l its
  | [], _, _, _, _ => trivial
  | x :: rest, its, hnd, hV, hblk => by
    have h0 := hblk 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil] at h0
    obtain ⟨A, B, C, rfl, hk, hB⟩ := h0
    have hB0 : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun it h => by simpa using hB it h
    subst hB0
    have hkA : ∀ a ∈ A, a.key ≠ x.1 := fun a ha => hk a (by simp [ha])
    have hkC : ∀ a ∈ C, a.key ≠ x.1 := fun a ha => hk a (by simp [ha])
    have hfil : (A ++ nearI x :: ([] ++ farI x :: C)).filter (fun it => decide (it.key ≠ x.1)) = A ++ C := by
      rw [List.filter_append, List.filter_cons_of_neg (by simp [nearI]), List.nil_append,
        List.filter_cons_of_neg (by simp [farI]), filter_key_ne hkA, filter_key_ne hkC]
    obtain ⟨hVa, hVb⟩ := hV x List.mem_cons_self
    obtain ⟨key, p, inv⟩ := x
    refine ⟨A, nearI (key, p, inv), farI (key, p, inv), C, by simp, hkA, rfl, rfl, hkC, hVa, hVb, ?_⟩
    have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hx : key ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    refine sbClosesItems_of_blocks ws V rest (A ++ C) hnd' (fun y hy => hV y (List.mem_cons_of_mem _ hy))
      fun i hi => ?_
    have h₁ := hblk (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons] at h₁
    have hxy : rest[i].1 ≠ key := fun e => hx (e ▸ List.mem_map_of_mem (List.getElem_mem hi))
    have h₂ := CloseBlock.filter (y := (key, p, inv)) h₁ hxy
    rwa [hfil] at h₂

theorem Record.sbV_sides (r : Record) (d : ℕ) (x : ℕ × ℕ × Bool) (hx : r.sbInv x.1 = x.2.2) :
    r.sbV d (nearI x) = closeWord (r.sb d).program x.2.1 (!x.2.2) ∧
      r.sbV d (farI x) = WordNode.dualWord (closeWord (r.sb d).program x.2.1 (!x.2.2)) := by
  obtain ⟨key, p, inv⟩ := x
  simp only at hx
  unfold Record.sbV itemWordBy nearI farI closeWord crossWord
  simp only [hx]
  cases inv <;> simp [dualWord_dualWord_sb]

/-- **The removed crossings close in turn on the merged reading before the normal forms**, when their sides stand in
blocks there. -/
theorem Record.sb_closesItems {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInv K r) (h : SBShape r d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    SbClosesItems (r.sb d).program (r.sbV d) (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d) :=
  sbClosesItems_of_blocks _ _ _ _ (Record.sb_stub_keys_nodup hI d h)
    (fun x hx => r.sbV_sides d x (Record.sb_stub_inv hI d x hx)) hblk

section Pipe

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {d : ℕ}

/-- **The merged content with its form, item by item, from the blocks of the removed crossings** (proof of
Lemma 14.23, `Boxes`): when the sides of the removed crossings stand in blocks in the merged reading before the normal
forms, the pipeline keeps the invariants of the expressions, its content reads the strings of the items of the merged
reading without the removed crossings, and the letters of the closings fit. -/
theorem sbPipe_words_blocks (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hFS : SBFaceShape r d)
    (hS : SBShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K) ∧
      (r.sbPipe d ops).FaceW K 0 ((stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).map (r.sbV d)) ∧
      (∃ more : WordProgram, (r.sbPipe d ops).program = (r.sb d).program ++ more) ∧
      SbClosesFit (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
        ((r.sbReading₀ d).flatMap (r.sbV d)) :=
  sbPipe_words_sb hK hdim PL ops hrot M hbl hI hfs hon hFS hR₁ hR₂ (Record.sb_closesItems hI hS hblk)

end Pipe

end SymPlGH.Paper.Section14Record
