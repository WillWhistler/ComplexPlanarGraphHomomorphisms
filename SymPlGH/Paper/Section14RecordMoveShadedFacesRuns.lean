module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesItems
public import SymPlGH.Paper.Section14RecordNormRecBlocks
public import SymPlGH.Paper.Section14RecordNormRecGaps

/-!
# The contour of a re-rooted tree with a graft (proof of Lemma 14.23)

Re-rooted at a corner leaf `k`, a tree of a record reads its contour from `k`: the part after `k`, the tree attached
at the old root, the part before `k`, the items of the crossings on the path re-keyed (`RTree.reroot` of their sides,
`citemReroot`) (`RTree.citems_rerootIn`). A tree put in place of a corner leaf that occurs once is read in its place
(`RTree.citems_sbSubstCorner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
theorem RTree.citems_key : ∀ t : RTree, ∀ it, Sum.inl it ∈ t.citems → it.key ∈ t.keys
  | .equality cs, it, hi => RForest.citems_key cs it hi
  | .crossing key p _ c, it, hi => by
    have hi' : it = ⟨key, some false, p⟩ ∨ Sum.inl it ∈ c.citems ∨ it = ⟨key, some true, p⟩ := by
      simpa [RTree.citems, or_assoc] using hi
    rcases hi' with rfl | hi | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.citems_key c it hi]
    · simp [RTree.keys]
  | .readout key _ p _, it, hi => by
    simp only [RTree.citems, List.mem_singleton] at hi
    cases hi; simp [RTree.keys]
  | .corner _, it, hi => by simp [RTree.citems] at hi

theorem RForest.citems_key : ∀ cs : RForest, ∀ it, Sum.inl it ∈ cs.citems → it.key ∈ cs.keys
  | .nil, it, hi => by simp [RForest.citems] at hi
  | .cons t rest, it, hi => by
    simp only [RForest.citems, List.mem_append] at hi
    rcases hi with hi | hi
    · simp [RForest.keys, RTree.citems_key t it hi]
    · simp [RForest.keys, RForest.citems_key rest it hi]
end

/-- **An item of a contour re-keyed on a path.** -/
def citemReroot (b : ℕ) (keys : List ℕ) : RItem ⊕ ℕ → RItem ⊕ ℕ
  | .inl it => .inl (it.reroot b keys)
  | .inr c => .inr c

theorem RItem.reroot_of_not_mem {b : ℕ} {keys : List ℕ} {it : RItem} (h : it.key ∉ keys) : it.reroot b keys = it := by
  unfold RItem.reroot; rw [if_neg h]

theorem citemReroot_cons_of_not_mem (b key : ℕ) (keys : List ℕ) (x : RItem ⊕ ℕ)
    (h : ∀ it, x = .inl it → it.key ≠ key) : citemReroot b (key :: keys) x = citemReroot b keys x := by
  rcases x with it | c
  · simp only [citemReroot, Sum.inl.injEq]
    unfold RItem.reroot
    have hk : it.key ≠ key := h it rfl
    by_cases hm : it.key ∈ keys
    · rw [if_pos (List.mem_cons_of_mem _ hm), if_pos hm]
    · rw [if_neg (by simp [hk, hm]), if_neg hm]
  · rfl

theorem citemReroot_of_keys (b : ℕ) (keys : List ℕ) (x : RItem ⊕ ℕ) (h : ∀ it, x = .inl it → it.key ∉ keys) :
    citemReroot b keys x = x := by
  rcases x with it | c
  · simp only [citemReroot, RItem.reroot_of_not_mem (h it rfl)]
  · rfl

theorem map_citemReroot_cons (b key : ℕ) (keys : List ℕ) (L : List (RItem ⊕ ℕ))
    (h : ∀ it, Sum.inl it ∈ L → it.key ≠ key) : L.map (citemReroot b (key :: keys)) = L.map (citemReroot b keys) :=
  List.map_congr_left fun x hx => citemReroot_cons_of_not_mem b key keys x fun it e => h it (e ▸ hx)

theorem map_citemReroot_id (b : ℕ) (keys : List ℕ) (L : List (RItem ⊕ ℕ))
    (h : ∀ it, Sum.inl it ∈ L → it.key ∉ keys) : L.map (citemReroot b keys) = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun x hx => citemReroot_of_keys b keys x fun it e => h it (e ▸ hx)

theorem RTree.sbPathKeys_crossing (key p : ℕ) (inv : Bool) (c : RTree) (k : ℕ) (hk : k ∈ c.cornerNames) :
    (RTree.crossing key p inv c).sbPathKeys k = key :: c.sbPathKeys k := by
  simp [RTree.sbPathKeys, hk]

mutual
/-- **The contour of a re-rooted tree**: re-rooted at the corner leaf `k`, the part after `k`, the attached tree, the
part before `k`, the items on the path re-keyed. -/
theorem RTree.citems_rerootIn (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames → t.keys.Nodup →
    ∃ P Q, t.citems = P ++ Sum.inr k :: Q ∧
      (t.rerootIn b k H).citems =
        Q.map (citemReroot b (t.sbPathKeys k)) ++ H.citems ++ P.map (citemReroot b (t.sbPathKeys k))
  | .equality cs, H, hk, hnd => by
    obtain ⟨P, Q, e₁, e₂⟩ := RForest.citems_rerootIn b k cs H [] (by simpa [RTree.cornerNames] using hk)
      (by simpa [RTree.keys] using hnd)
    exact ⟨P, Q, by simpa [RTree.citems] using e₁, by simpa [RTree.rerootIn, RTree.sbPathKeys] using e₂⟩
  | .crossing key p inv c, H, hk, hnd => by
    have hkc : k ∈ c.cornerNames := by simpa [RTree.cornerNames] using hk
    simp only [RTree.keys, List.nodup_cons] at hnd
    obtain ⟨P, Q, e₁, e₂⟩ := RTree.citems_rerootIn b k c (.crossing (b + key) p (!inv) H) hkc hnd.2
    have hnotc : ∀ it, Sum.inl it ∈ c.citems → it.key ≠ key := fun it hi e => hnd.1 (e ▸ RTree.citems_key c it hi)
    have hP : ∀ it, Sum.inl it ∈ P → it.key ≠ key := fun it hi => hnotc it (by rw [e₁]; simp [hi])
    have hQ : ∀ it, Sum.inl it ∈ Q → it.key ≠ key := fun it hi => hnotc it (by rw [e₁]; simp [hi])
    refine ⟨.inl ⟨key, some false, p⟩ :: P, Q ++ [.inl ⟨key, some true, p⟩], ?_, ?_⟩
    · simp [RTree.citems, e₁]
    · rw [RTree.sbPathKeys_crossing key p inv c k hkc]
      simp only [List.map_append, List.map_cons, List.map_nil]
      rw [map_citemReroot_cons b key _ P hP, map_citemReroot_cons b key _ Q hQ]
      simp only [RTree.rerootIn, e₂, RTree.citems, List.map_cons, List.map_nil, citemReroot, RItem.reroot,
        List.mem_cons, true_or, if_true, Bool.not_false, Bool.not_true, List.append_assoc, List.cons_append,
        List.nil_append, List.singleton_append]
  | .readout _ _ _ _, H, hk, _ => by simp [RTree.cornerNames] at hk
  | .corner c, H, hk, _ => by
    have : c = k := (by simpa [RTree.cornerNames] using hk : k = c).symm
    subst this
    exact ⟨[], [], by simp [RTree.citems], by simp [RTree.rerootIn]⟩

/-- The contour of a forest re-rooted at the corner leaf `k`, the trees `pre` before it already passed. -/
theorem RForest.citems_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    (pre.flatMap RTree.keys ++ cs.keys).Nodup →
    ∃ P Q, pre.reverse.flatMap RTree.citems ++ cs.citems = P ++ Sum.inr k :: Q ∧
      (RForest.rerootIn b k cs H pre).citems =
        Q.map (citemReroot b (cs.sbPathKeys k)) ++ H.citems ++ P.map (citemReroot b (cs.sbPathKeys k))
  | .nil, _, _, hk, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk, hnd => by
    simp only [RForest.rerootIn, RForest.sbPathKeys]
    by_cases ht : k ∈ t.cornerNames
    · simp only [ht, ↓reduceIte]
      have hndt : t.keys.Nodup := by
        have := hnd; simp only [RForest.keys, List.nodup_append] at this; exact this.2.1.1
      obtain ⟨P, Q, e₁, e₂⟩ := RTree.citems_rerootIn b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) ht hndt
      -- items of the trees other than `t` are off the path
      have hoff : ∀ it, Sum.inl it ∈ rest.citems ++ pre.reverse.flatMap RTree.citems → it.key ∉ t.sbPathKeys k := by
        intro it hi hp
        have hpk := RTree.sbPathKeys_sub k t _ hp
        simp only [List.mem_append, List.mem_flatMap, List.mem_reverse] at hi
        have := hnd
        simp only [RForest.keys, List.nodup_append] at this
        rcases hi with hi | ⟨u, hu, hi⟩
        · exact this.2.1.2.2 _ hpk _ (RForest.citems_key rest it hi) rfl
        · exact this.2.2 _ (List.mem_flatMap.mpr ⟨u, hu, RTree.citems_key u it hi⟩) _
            (List.mem_append_left _ hpk) rfl
      refine ⟨pre.reverse.flatMap RTree.citems ++ P, Q ++ rest.citems, ?_, ?_⟩
      · simp only [RForest.citems, e₁, List.append_assoc, List.cons_append]
      · rw [e₂]
        simp only [RTree.citems, RForest.citems_ofTrees, List.flatMap_append, List.flatMap_cons,
          RForest.citems_trees, List.map_append, List.append_assoc]
        rw [map_citemReroot_id b _ rest.citems fun it hi => hoff it (List.mem_append_left _ hi),
          map_citemReroot_id b _ (pre.reverse.flatMap RTree.citems)
            fun it hi => hoff it (List.mem_append_right _ hi)]
    · simp only [ht, ↓reduceIte]
      have hk' : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left ht
      have hnd' : ((t :: pre).flatMap RTree.keys ++ rest.keys).Nodup := by
        have h1 : (pre.flatMap RTree.keys ++ t.keys ++ rest.keys).Nodup := by
          simpa [RForest.keys, List.append_assoc] using hnd
        have hp : ((t.keys ++ pre.flatMap RTree.keys) ++ rest.keys).Perm
            ((pre.flatMap RTree.keys ++ t.keys) ++ rest.keys) := List.perm_append_comm.append_right _
        simpa [List.flatMap_cons, List.append_assoc] using hp.nodup_iff.mpr h1
      obtain ⟨P, Q, e₁, e₂⟩ := RForest.citems_rerootIn b k rest H (t :: pre) hk' hnd'
      refine ⟨P, Q, ?_, e₂⟩
      rw [← e₁]
      simp [RForest.citems, List.flatMap_append, List.append_assoc]
end

/-- A corner leaf replaced by the contour of a tree. -/
def substCitem (k : ℕ) (L : List (RItem ⊕ ℕ)) : RItem ⊕ ℕ → List (RItem ⊕ ℕ)
  | .inr c => if c = k then L else [.inr c]
  | x => [x]

mutual
/-- **The contour of a tree with a tree in place of a corner leaf**: the contour with every occurrence of the leaf
replaced by the contour of the tree put in. -/
theorem RTree.citems_sbSubstCorner (k : ℕ) (s : RTree) : ∀ t : RTree,
    (RTree.sbSubstCorner k s t).citems = t.citems.flatMap (substCitem k s.citems)
  | .equality cs => by
    simp only [RTree.sbSubstCorner, RTree.citems]
    exact RForest.citems_sbSubstCorner k s cs
  | .crossing key p inv c => by
    simp only [RTree.sbSubstCorner, RTree.citems, RTree.citems_sbSubstCorner k s c, List.flatMap_cons,
      List.flatMap_append, substCitem]
    simp
  | .readout key k' p d => by simp [RTree.sbSubstCorner, RTree.citems, substCitem]
  | .corner c => by
    simp only [RTree.sbSubstCorner, RTree.citems, List.flatMap_cons, List.flatMap_nil, List.append_nil, substCitem]
    by_cases h : c = k
    · subst h; simp
    · simp [h, RTree.citems]

theorem RForest.citems_sbSubstCorner (k : ℕ) (s : RTree) : ∀ cs : RForest,
    (cs.sbSubstCorner k s).citems = cs.citems.flatMap (substCitem k s.citems)
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.sbSubstCorner, RForest.citems, List.flatMap_append, RTree.citems_sbSubstCorner k s t,
      RForest.citems_sbSubstCorner k s rest]
end

/-! ## Runs -/

theorem runs_map_citemReroot (b : ℕ) (keys : List ℕ) (L : List (RItem ⊕ ℕ)) :
    contourRuns (L.map (citemReroot b keys)) = (contourRuns L).map fun g => g.map fun it => it.reroot b keys := by
  have h := runs_flatMap (fun x => [citemReroot b keys x]) (fun it : RItem => [it.reroot b keys]) id
    (fun a => rfl) (fun c => rfl) L
  have e : ∀ {γ δ : Type} (f : γ → δ) (l : List γ), l.flatMap (fun x => [f x]) = l.map f := fun f l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp [ih]
  rw [← e, h]
  exact List.map_congr_left fun g _ => e _ g

/-- **A run of a tree, re-keyed, is a run of the tree re-rooted at a corner leaf**, the old root attached as a corner
leaf. -/
theorem runs_rerootIn (b k c : ℕ) (t : RTree) (hk : k ∈ t.cornerNames) (hnd : t.keys.Nodup) {G : List RItem}
    (hG : G ∈ contourRuns t.citems) :
    G.map (fun it => it.reroot b (t.sbPathKeys k)) ∈ contourRuns (t.rerootIn b k (.corner c)).citems := by
  obtain ⟨P, Q, e₁, e₂⟩ := RTree.citems_rerootIn b k t (.corner c) hk hnd
  rw [e₁, runs_append_corner] at hG
  rw [e₂, show (RTree.corner c).citems = [.inr c] from rfl, List.append_assoc, List.singleton_append,
    runs_append_corner, runs_map_citemReroot, runs_map_citemReroot]
  rcases List.mem_append.mp hG with h | h
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · exact List.mem_append_left _ (List.mem_map_of_mem h)

end SymPlGH.Paper.Section14Record
