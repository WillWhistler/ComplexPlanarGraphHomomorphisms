module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvTreesRec

/-!
# The unshaded bigon on records: the keys after the visit (Theorem 14.10, `The diagram`)

The keys of the trees after the visit are the old keys, without `κQ`, and the new keys: `b + x` for the visited root
`x` and for the visited corner `x` whose leaf gets a crossing, `b + count·(j+1) + e` for the `j`-th hanging tree on the
edge `e` of `F₁` (`visitBase_keys_perm`). The old keys lie below `b`, the new ones at or above it, and the new ones are
distinct: the roots are distinct darts, the leaves of the visited corners have distinct names, and the darts lie below
`count` (`visitBase_keysNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A list mapped to two parts, element by element**, is the two parts listed one after the other, up to order. -/
theorem perm_flatMap_append {α β : Type} [DecidableEq β] (f a b : α → List β) :
    ∀ l : List α, (∀ x ∈ l, (f x).Perm (a x ++ b x)) → (l.flatMap f).Perm (l.flatMap a ++ l.flatMap b)
  | [], _ => List.Perm.refl _
  | x :: l, h => by
    have ih := perm_flatMap_append f a b l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.flatMap_cons]
    rw [List.perm_iff_count] at ih hx ⊢
    intro c
    have := ih c
    have := hx c
    simp only [List.count_append] at *
    omega

/-- The keys of hanging trees with a crossing put at each root. -/
theorem keys_mapIdx_crossing (P : ℕ) : ∀ (l : List (Bool × RTree)) (k : ℕ → ℕ),
    (((l.mapIdx fun j t => (t.1, RTree.crossing (k j) P false t.2)).map Prod.snd).flatMap RTree.keys).Perm
      ((l.map Prod.snd).flatMap RTree.keys ++ (List.range l.length).map k)
  | [], _ => by simp
  | t :: l, k => by
    have ih := keys_mapIdx_crossing P l (fun j => k (j + 1))
    simp only [List.mapIdx_cons, List.map_cons, List.flatMap_cons, RTree.keys, List.length_cons,
      List.range_succ_eq_map, List.map_map]
    rw [List.perm_iff_count] at ih ⊢
    intro c
    have := ih c
    simp only [List.count_append, List.count_cons, Function.comp_def, Nat.succ_eq_add_one] at *
    omega

theorem sublist_flatMap_of {α β : Type} {f g : α → List β} (h : ∀ x, (f x).Sublist (g x)) :
    ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => List.Sublist.refl _
  | x :: l => by simp only [List.flatMap_cons]; exact (h x).append (sublist_flatMap_of h l)

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The keys of the crossings above the visited roots. -/
def rootKeys : List ℕ := r.vertexTrees.flatMap fun v => if V.visited r v.1 then [V.cornerKey v.1] else []

/-- The keys of the crossings on the legs of the visited corners. -/
def leafKeys : List ℕ := r.vertexTrees.flatMap fun v => v.2.cornerNames.filterMap (V.leafKey r)

/-- The keys of the crossings at the roots of the hanging trees on the edges of `F₁`. -/
def fringeKeys : List ℕ :=
  r.stretches.flatMap fun s => if s.1 ∈ V.host r then (List.range s.2.length).map (V.fringeKey r s.1) else []

/-- The old keys that stay: those of the vertex trees without `κQ`, and those of the hanging trees. -/
def keptKeys : List ℕ :=
  (r.vertexTrees.flatMap fun v => (RTree.dropKey V.kQ v.2).keys) ++
    (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys

theorem vertexTree_keys_perm (v : ℕ × RTree) : (V.vertexTree r v).2.keys.Perm
    ((RTree.dropKey V.kQ v.2).keys ++
      ((if V.visited r v.1 then [V.cornerKey v.1] else []) ++ v.2.cornerNames.filterMap (V.leafKey r))) := by
  have hi : (V.innerTree r v.2).keys.Perm ((RTree.dropKey V.kQ v.2).keys ++ v.2.cornerNames.filterMap (V.leafKey r)) := by
    have := RTree.visitLeaves_keys_perm (V.leafKey r) V.PQ (RTree.dropKey V.kQ v.2)
    rw [RTree.dropKey_cornerNames] at this
    exact this
  rw [vertexTree_snd]
  split
  · simp only [RTree.keys, List.singleton_append]
    exact (hi.cons _).trans List.perm_middle.symm
  · simpa using hi

theorem stretchAfter_keys_perm (s : ℕ × List (Bool × RTree)) :
    (((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.keys).Perm
      ((s.2.map Prod.snd).flatMap RTree.keys ++
        (if s.1 ∈ V.host r then (List.range s.2.length).map (V.fringeKey r s.1) else [])) := by
  unfold stretchAfter
  split
  · next h => simpa [h] using keys_mapIdx_crossing V.PQ s.2 (V.fringeKey r s.1)
  · next h => simp [h]

/-- **The keys after the visit**: the kept keys and the new ones. -/
theorem visitBase_keys_perm : ((V.visitBase r).rtrees.flatMap RTree.keys).Perm
    (V.keptKeys r ++ (V.rootKeys r ++ V.leafKeys r ++ V.fringeKeys r)) := by
  have hv := perm_flatMap_append _ _ _ r.vertexTrees fun v _ => V.vertexTree_keys_perm r v
  have hv' := perm_flatMap_append (fun v : ℕ × RTree =>
      (if V.visited r v.1 then [V.cornerKey v.1] else []) ++ v.2.cornerNames.filterMap (V.leafKey r))
    (fun v => if V.visited r v.1 then [V.cornerKey v.1] else []) (fun v => v.2.cornerNames.filterMap (V.leafKey r))
    r.vertexTrees fun v _ => List.Perm.refl _
  have hs := perm_flatMap_append _ _ _ r.stretches fun s _ => V.stretchAfter_keys_perm r s
  have hs' : ((r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys) =
      r.stretches.flatMap fun s => (s.2.map Prod.snd).flatMap RTree.keys := List.flatMap_assoc
  have e : (V.visitBase r).rtrees.flatMap RTree.keys =
      (r.vertexTrees.flatMap fun v => (V.vertexTree r v).2.keys) ++
        r.stretches.flatMap fun s => ((V.stretchAfter r s).2.map Prod.snd).flatMap RTree.keys := by
    simp only [Record.rtrees, visitBase_vertexTrees, visitBase_stretches, List.flatMap_append, List.flatMap_assoc,
      List.flatMap_map, List.map_map]
    rfl
  rw [e]
  unfold keptKeys rootKeys leafKeys fringeKeys
  rw [hs']
  rw [List.perm_iff_count] at hv hv' hs ⊢
  intro c
  have := hv c
  have := hv' c
  have := hs c
  simp only [List.count_append] at *
  omega

/-! ## The new keys are distinct -/

theorem leafKey_spec {c κ : ℕ} (h : V.leafKey r c = some κ) : ∃ x < r.graph.count, κ = V.cornerKey x ∧
    V.visited r x = true ∧ isRoot r x = false ∧ r.graph.cornerNames.getD x 0 = c := by
  unfold leafKey at h
  cases hf : (List.range r.graph.count).find?
      (fun x => V.visited r x && !isRoot r x && r.graph.cornerNames.getD x 0 == c) with
  | none => rw [hf] at h; simp at h
  | some x =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hp := List.find?_some hf
    have hm := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
    exact ⟨x, hm, h.symm, hp.1.1, hp.1.2, hp.2⟩

theorem isRoot_of_vertex {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) : isRoot r v.1 = true := by
  unfold isRoot
  exact List.any_eq_true.mpr ⟨v, hv, by simp⟩

theorem cornerKey_lt_fringeKey {x : ℕ} (hx : x < r.graph.count) (e j : ℕ) : V.cornerKey x < V.fringeKey r e j := by
  unfold cornerKey fringeKey
  have : r.graph.count ≤ r.graph.count * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem fringeKey_inj {e e' j j' : ℕ} (he : e < r.graph.count) (he' : e' < r.graph.count)
    (h : V.fringeKey r e j = V.fringeKey r e' j') : e = e' ∧ j = j' := by
  unfold fringeKey at h
  have h' : r.graph.count * (j + 1) + e = r.graph.count * (j' + 1) + e' := by omega
  have hm := congrArg (· % r.graph.count) h'
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt he'] at hm
  subst hm
  have : r.graph.count * (j + 1) = r.graph.count * (j' + 1) := by omega
  have := Nat.eq_of_mul_eq_mul_left (by omega) this
  exact ⟨rfl, by omega⟩

variable {r V}

theorem rootKeys_mem {κ : ℕ} (h : κ ∈ V.rootKeys r) : ∃ v ∈ r.vertexTrees, κ = V.cornerKey v.1 := by
  unfold rootKeys at h
  obtain ⟨v, hv, hk⟩ := List.mem_flatMap.mp h
  split at hk
  · exact ⟨v, hv, List.mem_singleton.mp hk⟩
  · simp at hk

theorem leafKeys_mem {κ : ℕ} (h : κ ∈ V.leafKeys r) : ∃ c, V.leafKey r c = some κ := by
  unfold leafKeys at h
  obtain ⟨v, -, hk⟩ := List.mem_flatMap.mp h
  obtain ⟨c, -, hc⟩ := List.mem_filterMap.mp hk
  exact ⟨c, hc⟩

theorem fringeKeys_mem {κ : ℕ} (h : κ ∈ V.fringeKeys r) :
    ∃ s ∈ r.stretches, ∃ j, κ = V.fringeKey r s.1 j := by
  unfold fringeKeys at h
  obtain ⟨s, hs, hk⟩ := List.mem_flatMap.mp h
  split at hk
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
    exact ⟨s, hs, j, rfl⟩
  · simp at hk

theorem newKeys_ge (κ : ℕ) (h : κ ∈ V.rootKeys r ++ V.leafKeys r ++ V.fringeKeys r) : V.b ≤ κ := by
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨v, -, rfl⟩ := rootKeys_mem h; unfold cornerKey; omega
  · obtain ⟨c, hc⟩ := leafKeys_mem h
    obtain ⟨x, -, rfl, -⟩ := V.leafKey_spec r hc
    unfold cornerKey; omega
  · obtain ⟨s, -, j, rfl⟩ := fringeKeys_mem h; unfold fringeKey; omega

theorem nodup_flatMap_of {α : Type} {l : List α} {f : α → List ℕ} (hl : ∀ x ∈ l, (f x).Nodup)
    (hd : List.Pairwise (fun x y => ∀ a ∈ f x, ∀ b ∈ f y, a ≠ b) l) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (List.pairwise_cons.mp hd).2,
      fun a ha b hb => ?_⟩
    obtain ⟨y, hy, hb⟩ := List.mem_flatMap.mp hb
    exact (List.pairwise_cons.mp hd).1 y hy a ha b hb

/-- **The new keys are distinct.** -/
theorem newKeys_nodup (hs : VisitSpot r V) (hsk : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches,
    s.1 < r.graph.count) : (V.rootKeys r ++ V.leafKeys r ++ V.fringeKeys r).Nodup := by
  -- the root keys
  have hroot : (V.rootKeys r).Nodup := by
    have e : V.rootKeys r = ((r.vertexTrees.filter fun v => V.visited r v.1).map Prod.fst).map V.cornerKey := by
      unfold rootKeys
      induction r.vertexTrees with
      | nil => rfl
      | cons v l ih => by_cases h : V.visited r v.1 = true <;> simp [h, ih]
    rw [e]
    refine List.Nodup.map (fun x y h => by unfold cornerKey at h; omega) ?_
    exact (List.Sublist.map _ List.filter_sublist).nodup hs.roots_nodup
  -- the leaf keys
  have hleaf : (V.leafKeys r).Nodup := by
    have e : V.leafKeys r = ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).filterMap (V.leafKey r) := by
      unfold leafKeys; rw [List.filterMap_flatMap, List.flatMap_map]
    rw [e]
    refine List.Nodup.filterMap (fun c c' κ hc hc' => ?_) hs.names_nodup
    obtain ⟨x, -, rfl, -, -, rfl⟩ := V.leafKey_spec r hc
    obtain ⟨x', -, e', -, -, rfl⟩ := V.leafKey_spec r hc'
    unfold cornerKey at e'
    have : x = x' := by omega
    rw [this]
  -- the fringe keys
  have hfr : (V.fringeKeys r).Nodup := by
    unfold fringeKeys
    refine nodup_flatMap_of (fun s hs₀ => ?_) ?_
    · split
      · exact List.Nodup.map (fun j j' h => (V.fringeKey_inj r (hsk.2 s hs₀) (hsk.2 s hs₀) h).2) List.nodup_range
      · exact List.nodup_nil
    · have hp := List.pairwise_map.mp hsk.1
      refine List.Pairwise.imp_of_mem ?_ hp
      intro s s' hs₀ hs₀' hne a ha b hb hab
      split at ha
      · split at hb
        · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
          obtain ⟨j', -, rfl⟩ := List.mem_map.mp hb
          exact hne (V.fringeKey_inj r (hsk.2 s hs₀) (hsk.2 s' hs₀') hab).1
        · simp at hb
      · simp at ha
  -- across the three
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hroot, hleaf, fun a ha b hb hab => ?_⟩, hfr, fun a ha b hb hab => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := rootKeys_mem ha
    obtain ⟨c, hc⟩ := leafKeys_mem hb
    obtain ⟨x, -, rfl, -, hx, -⟩ := V.leafKey_spec r hc
    unfold cornerKey at hab
    have : v.1 = x := by omega
    rw [← this, isRoot_of_vertex r hv] at hx
    exact Bool.noConfusion hx
  · obtain ⟨s, -, j, rfl⟩ := fringeKeys_mem hb
    have hlt : ∃ x < r.graph.count, a = V.cornerKey x := by
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨v, hv, rfl⟩ := rootKeys_mem h
        exact ⟨v.1, hs.roots_lt v hv, rfl⟩
      · obtain ⟨c, hc⟩ := leafKeys_mem h
        obtain ⟨x, hx, rfl, -⟩ := V.leafKey_spec r hc
        exact ⟨x, hx, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hlt
    exact absurd hab (Nat.ne_of_lt (V.cornerKey_lt_fringeKey r hx _ _))

/-- **The keys of the trees after the visit are distinct.** -/
theorem visitBase_keysNodup (hs : VisitSpot r V) (hk : (r.rtrees.flatMap RTree.keys).Nodup)
    (hsk : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count) :
    ((V.visitBase r).rtrees.flatMap RTree.keys).Nodup := by
  refine (V.visitBase_keys_perm r).nodup_iff.mpr ?_
  have hsub : (V.keptKeys r).Sublist (r.rtrees.flatMap RTree.keys) := by
    unfold keptKeys
    simp only [Record.rtrees, List.flatMap_append]
    refine List.Sublist.append ?_ ?_
    · rw [List.flatMap_map]
      exact sublist_flatMap_of (fun v : ℕ × RTree => RTree.dropKey_keys_sublist V.kQ v.2) _
    · exact List.Sublist.refl _
  rw [List.nodup_append]
  refine ⟨hsub.nodup hk, newKeys_nodup hs hsk, fun a ha b hb hab => ?_⟩
  have h₁ := hs.b_fresh a (hsub.subset ha)
  have h₂ := newKeys_ge b hb
  omega

end WBVisitKeys

end SymPlGH.Paper.Section14Record
