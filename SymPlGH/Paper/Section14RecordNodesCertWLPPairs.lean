module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedTrack
public import SymPlGH.Paper.Section14RecordMoveWLPDeadLeaf

/-!
# The record after the move at an unshaded doubled leaf reads its items as before (Lemma 14.39 (b))

Every crossing of a tree of the record after the move for one term at an unshaded doubled leaf, with the empty leaf
tree left out of the stretches (`wlpDead`), is a crossing of a tree of the record before it, with the same
orientation: the trees are kept, regrouped into stretches, and the tree of the hub keeps the crossings of its further
legs (`wlpDead_crossings_sub`). The keys of the record before being distinct, every item of the record after reads
the node and the orientation that it reads before (`Record.wlpDead_wlpItemPair`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Lookups -/

theorem lookup_cons_ne_cw {β : Type} {k a : ℕ} {b : β} (l : List (ℕ × β)) (h : k ≠ a) :
    ((a, b) :: l).lookup k = l.lookup k := by
  rw [List.lookup_cons]
  have : (k == a) = false := by simpa using h
  rw [this]

theorem lookup_mem_cw {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {w : β}, l.lookup k = some w → (k, w) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: l, k, w, h => by
    by_cases hk : k = a
    · subst hk
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · rw [lookup_cons_ne_cw _ hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem_cw h)

theorem lookup_some_of_mem_cw {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {v : β}, (k, v) ∈ l → ∃ w, l.lookup k = some w
  | [], _, _, h => by simp at h
  | (a, b) :: l, k, v, h => by
    by_cases hk : k = a
    · subst hk; exact ⟨b, List.lookup_cons_self⟩
    · rw [lookup_cons_ne_cw _ hk]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1 hk
      · exact lookup_some_of_mem_cw h

theorem lookup_of_mem_nodup_cw {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {v : β}, (l.map Prod.fst).Nodup →
    (k, v) ∈ l → l.lookup k = some v
  | [], _, _, _, h => by simp at h
  | (a, b) :: l, k, v, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact List.lookup_cons_self
    · have hk : k ≠ a := fun e => hnd.1 (by rw [← e]; exact List.mem_map.mpr ⟨_, h, rfl⟩)
      rw [lookup_cons_ne_cw _ hk]
      exact lookup_of_mem_nodup_cw hnd.2 h

theorem crossingsKI_flat_sub_cw : ∀ ts : List RTree,
    ((ts.flatMap RTree.crossingsKI).map Prod.fst).Sublist (ts.flatMap RTree.keys)
  | [] => by simp
  | t :: ts => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append]
    exact (RTree.crossingsKI_keys_sub t).append (crossingsKI_flat_sub_cw ts)

/-! ## Items read alike -/

/-- **Items read alike**: when every crossing of the trees of `s` is one of the trees of `r`, whose keys are
distinct, every item of a tree of `s` reads in `s` the node and the orientation it reads in `r`. -/
theorem Record.wlpItemPair_of_crossings {s r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hsub : ∀ x ∈ s.rtrees.flatMap RTree.crossingsKI, x ∈ r.rtrees.flatMap RTree.crossingsKI)
    {it : RItem} (hit : it ∈ s.rtrees.flatMap RTree.ritems) : s.wlpItemPair it = r.wlpItemPair it := by
  have key : it.side.isSome → (s.rtrees.map (RTree.invOf it.key)).reduceOption.headD false =
      (r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false := by
    intro hsd
    rw [reduceOption_headD_lookup, reduceOption_headD_lookup]
    obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp hit
    obtain ⟨v, hv⟩ := RTree.side_crossingsKI t it hti hsd
    obtain ⟨w, hw⟩ := lookup_some_of_mem_cw (List.mem_flatMap.mpr ⟨t, ht, hv⟩)
    have hr := lookup_of_mem_nodup_cw ((crossingsKI_flat_sub_cw r.rtrees).nodup hnd) (hsub _ (lookup_mem_cw hw))
    rw [hw, hr]
  unfold Record.wlpItemPair
  rcases hsd : it.side with _ | b
  · rfl
  · have := key (by simp [hsd])
    cases b <;> simp only [this]

/-! ## The trees after the move -/

theorem Record.stretchAt_mem_rtrees (r : Record) (i : ℕ) {t : RTree} (ht : t ∈ (r.stretchAt i).map Prod.snd) :
    t ∈ r.rtrees := by
  unfold Record.stretchAt at ht
  rcases h : r.stretches.lookup i with _ | l
  · rw [h] at ht; simp at ht
  · rw [h] at ht
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, l), lookup_mem_cw h, by simpa using ht⟩)

theorem Record.vertexTreeAt_mem_rtrees (r : Record) (i : ℕ) :
    r.vertexTreeAt i ∈ r.rtrees ∨ r.vertexTreeAt i = .equality .nil := by
  unfold Record.vertexTreeAt
  rcases h : r.vertexTrees.lookup i with _ | t
  · exact .inr rfl
  · exact .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(i, t), lookup_mem_cw h, rfl⟩))

theorem hubAfter_crossingsKI (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) {x : ℕ × Bool}
    (hx : x ∈ (hubAfter ro th).crossingsKI) : x ∈ th.crossingsKI := by
  rcases ro with _ | ⟨key, k, p⟩
  · rcases th with _ | ⟨t, _ | ⟨t', th'⟩⟩
    · simpa [hubAfter, RTree.crossingsKI] using hx
    · simpa [hubAfter, RForest.crossingsKI] using hx
    · simpa [hubAfter, RTree.crossingsKI] using hx
  · rcases th with _ | ⟨t, th'⟩
    · simp [hubAfter, RTree.crossingsKI] at hx
    · simpa [hubAfter, RTree.crossingsKI, RForest.crossingsKI] using hx

theorem hubSplit_crossingsKI {T : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit T = some (U, cz, th)) {x : ℕ × Bool} (hx : x ∈ th.crossingsKI) : x ∈ T.crossingsKI := by
  rcases leafHub_cases h with ⟨k, p, inv, -, rfl | ⟨rfl, rfl⟩⟩ | ⟨-, rfl | ⟨rfl, rfl⟩⟩
  · simp [RTree.crossingsKI, RForest.crossingsKI, hx]
  · simp [RForest.crossingsKI] at hx
  · simp [RTree.crossingsKI, RForest.crossingsKI, hx]
  · simp [RForest.crossingsKI] at hx

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission}

/-- **The crossings after the move are crossings before it**, with their orientations. -/
theorem wlpDead_crossings_sub {r R : Record} {d : ℕ} (hR : wlpStep ops lk r d = some R) :
    ∀ x ∈ (wlpDead r d R).rtrees.flatMap RTree.crossingsKI, x ∈ r.rtrees.flatMap RTree.crossingsKI := by
  obtain ⟨U, cz, th, hs, -, hv, hst, -⟩ := wlpStep_parts hR
  have hT : r.vertexTreeAt (r.graph.leafR₂ d) ∈ r.rtrees := by
    rcases r.vertexTreeAt_mem_rtrees (r.graph.leafR₂ d) with h | h
    · exact h
    · rw [h] at hs; simp [hubSplit] at hs
  -- a tree of a stretch or of the leaf interval
  have hS : ∀ i t, t ∈ (r.stretchAt i).map Prod.snd → ∀ x ∈ t.crossingsKI, x ∈ r.rtrees.flatMap RTree.crossingsKI :=
    fun i t ht x hx => List.mem_flatMap.mpr ⟨t, r.stretchAt_mem_rtrees i ht, hx⟩
  have hI : ∀ t, t ∈ (r.leafInterval d).map Prod.snd → ∀ x ∈ t.crossingsKI,
      x ∈ r.rtrees.flatMap RTree.crossingsKI := by
    intro t ht x hx
    unfold Record.leafInterval at ht
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at ht
    rcases ht with ht | rfl | ht
    · exact hS _ t ht x hx
    · rcases r.vertexTreeAt_mem_rtrees d with h | h
      · exact List.mem_flatMap.mpr ⟨_, h, hx⟩
      · rw [h] at hx; simp [RTree.crossingsKI, RForest.crossingsKI] at hx
    · exact hS _ t ht x hx
  intro x hx
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
  unfold Record.rtrees at ht
  rcases List.mem_append.mp ht with ht | ht
  · -- a tree of a vertex
    have hv' : (wlpDead r d R).vertexTrees = R.vertexTrees := rfl
    rw [hv', hv] at ht
    unfold Record.leafVertexTrees at ht
    simp only [List.map_cons, List.mem_cons, List.map_map, List.mem_map, List.mem_filter, Function.comp] at ht
    rcases ht with rfl | ⟨v, ⟨hvm, -⟩, rfl⟩
    · exact List.mem_flatMap.mpr ⟨_, hT, hubSplit_crossingsKI hs (hubAfter_crossingsKI _ _ hxt)⟩
    · exact List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hvm), hxt⟩
  · -- a tree of a stretch
    obtain ⟨s, hsm, hts⟩ := List.mem_flatMap.mp ht
    unfold wlpDead at hsm
    split at hsm
    · unfold Record.leafStretchesDead at hsm
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hsm
      dsimp only at hts
      split at hts
      · simp only [List.map_append, List.mem_append] at hts
        rcases hts with h | h | h
        · exact hS _ t h x hxt
        · exact hS _ t h x hxt
        · exact hS _ t h x hxt
      · exact hS _ t hts x hxt
    · rw [hst] at hsm
      unfold Record.leafStretches at hsm
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hsm
      dsimp only at hts
      split at hts
      · simp only [List.map_append, List.mem_append] at hts
        rcases hts with h | h
        · exact hS _ t h x hxt
        · exact hI t h x hxt
      · exact hS _ t hts x hxt

/-- **Every item of the record after the move reads as before** (Lemma 14.39 (b)). -/
theorem Record.wlpDead_wlpItemPair {r R : Record} {d : ℕ} (hR : wlpStep ops lk r d = some R)
    (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hit : ∀ it ∈ (wlpDead r d R).allItems, it ∈ (wlpDead r d R).rtrees.flatMap RTree.ritems)
    {it : RItem} (h : it ∈ (wlpDead r d R).allItems) : (wlpDead r d R).wlpItemPair it = r.wlpItemPair it :=
  Record.wlpItemPair_of_crossings hnd (wlpDead_crossings_sub hR) (hit it h)

end SymPlGH.Paper.Section14Record
