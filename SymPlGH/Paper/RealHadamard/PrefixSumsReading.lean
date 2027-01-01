module

public import SymPlGH.Paper.RealHadamard.EulerRunExists

/-!
# The reading order of a run and its boundaries

Read the colours in reverse elimination order: the menu of the last step first. The menu of a
step is the list of variables it removes (`EulerStep.menu`). For a run that removes every
vertex, the reading order lists every vertex once (`readingOrder_nodup`,
`mem_readingOrder`), and the present vertices after the first `k` steps are exactly the variables
of the menus of the later steps (`alive_take`), an initial segment of the reading order
(`readingOrder_take_suffix`). For a position `p` of the reading order, `boundaryOf p` is the
number of steps before the step whose menu contains it; at that boundary the variables read up
to position `p` are the present vertices except at most one later variable of the same menu
(`boundary_spec`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- The variables removed by a step: its menu. -/
def EulerStep.menu : EulerStep V E → List V
  | .parallel _ _ => []
  | .isolated z => [z]
  | .degreeTwo z _ v _ _ => [z, v]

/-- The reading order: the menus in reverse elimination order. -/
def readingOrder (ss : List (EulerStep V E)) : List V := (ss.flatMap EulerStep.menu).reverse

/-- The number of variables removed by the steps after the first `k`. -/
def suffixLen (ss : List (EulerStep V E)) (k : ℕ) : ℕ := ((ss.drop k).flatMap EulerStep.menu).length

section Alive

variable {G : MultiGraph V E}

theorem FlatState.Legal.alive_next {S : FlatState V E} {t : EulerStep V E} (h : S.Legal G t) :
    S.alive = (S.next t).alive ∪ t.menu.toFinset ∧ Disjoint (S.next t).alive t.menu.toFinset ∧
      t.menu.Nodup := by
  cases t with
  | parallel e f => simp [FlatState.next, EulerStep.menu]
  | isolated z =>
    obtain ⟨hz, -⟩ := h
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · ext x
      simp only [FlatState.next, EulerStep.menu, Finset.mem_union, Finset.mem_erase,
        List.mem_toFinset, List.mem_singleton]
      constructor
      · intro hx
        by_cases h1 : x = z
        · exact Or.inr h1
        · exact Or.inl ⟨h1, hx⟩
      · rintro (⟨-, hx⟩ | rfl)
        · exact hx
        · exact hz
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [FlatState.next, Finset.mem_erase, List.mem_toFinset, EulerStep.menu,
        List.mem_singleton] at hx hx'
      exact hx.1 hx'
  | degreeTwo z u v e₁ e₂ =>
    obtain ⟨hz, -, hv, -, -, -, -, -, -, hvz, -⟩ := h
    refine ⟨?_, ?_, by simp [EulerStep.menu, Ne.symm hvz]⟩
    · ext x
      simp only [FlatState.next, EulerStep.menu, Finset.mem_union, Finset.mem_erase,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hx
        by_cases h1 : x = z
        · exact Or.inr (Or.inl h1)
        · by_cases h2 : x = v
          · exact Or.inr (Or.inr h2)
          · exact Or.inl ⟨h2, h1, hx⟩
      · rintro (⟨-, -, hx⟩ | rfl | rfl)
        · exact hx
        · exact hz
        · exact hv
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [FlatState.next, Finset.mem_erase, List.mem_toFinset, EulerStep.menu,
        List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx' with rfl | rfl
      · exact hx.2.1 rfl
      · exact hx.1 rfl

/-- Along a legal run, the present vertices at the start are those at the end together with the
menus, which are disjoint from them and repeat no variable. -/
theorem FlatState.LegalRun.alive_split :
    ∀ {S : FlatState V E} {ss : List (EulerStep V E)}, FlatState.LegalRun G S ss →
      S.alive = (S.run ss).alive ∪ (ss.flatMap EulerStep.menu).toFinset ∧
        Disjoint (S.run ss).alive (ss.flatMap EulerStep.menu).toFinset ∧
        (ss.flatMap EulerStep.menu).Nodup
  | _, [], _ => by simp [FlatState.run]
  | S, t :: ss, h => by
    obtain ⟨h1, h2, h3⟩ := h.1.alive_next
    obtain ⟨i1, i2, i3⟩ := FlatState.LegalRun.alive_split h.2
    simp only [FlatState.run, List.flatMap_cons, List.toFinset_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, i1, Finset.union_assoc, Finset.union_comm (t.menu.toFinset)]
    · rw [Finset.disjoint_union_right]
      refine ⟨?_, i2⟩
      rw [i1] at h2
      exact Finset.disjoint_of_subset_left Finset.subset_union_left h2
    · refine List.nodup_append.mpr ⟨h3, i3, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [i1] at h2
      exact Finset.disjoint_left.mp h2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))
        (List.mem_toFinset.mpr hx)

theorem FlatState.run_append_list (S : FlatState V E) (l₁ l₂ : List (EulerStep V E)) :
    S.run (l₁ ++ l₂) = (S.run l₁).run l₂ := by
  induction l₁ generalizing S with
  | nil => rfl
  | cons s l ih => exact ih (S.next s)

theorem FlatState.LegalRun.drop :
    ∀ {S : FlatState V E} {ss : List (EulerStep V E)} (k : ℕ), FlatState.LegalRun G S ss →
      FlatState.LegalRun G (S.run (ss.take k)) (ss.drop k)
  | _, [], _, _ => by simp [FlatState.LegalRun]
  | _, _ :: _, 0, h => h
  | S, _ :: _, k + 1, h => FlatState.LegalRun.drop k h.2

variable [Fintype V]

/-- For a run removing every vertex, the present vertices after the first `k` steps are the
variables of the later menus. -/
theorem FlatState.LegalRun.alive_take {ss : List (EulerStep V E)}
    (h : FlatState.LegalRun G FlatState.initial ss)
    (hfull : (FlatState.initial.run ss : FlatState V E).alive = ∅) (k : ℕ) :
    (FlatState.initial.run (ss.take k) : FlatState V E).alive =
      ((ss.drop k).flatMap EulerStep.menu).toFinset := by
  have hs := (h.drop k).alive_split
  rw [← FlatState.run_append_list, List.take_append_drop, hfull, Finset.empty_union] at hs
  exact hs.1

theorem readingOrder_nodup {ss : List (EulerStep V E)}
    (h : FlatState.LegalRun G FlatState.initial ss) : (readingOrder ss).Nodup :=
  List.nodup_reverse.mpr h.alive_split.2.2

theorem mem_readingOrder {ss : List (EulerStep V E)}
    (h : FlatState.LegalRun G FlatState.initial ss)
    (hfull : (FlatState.initial.run ss : FlatState V E).alive = ∅) (x : V) :
    x ∈ readingOrder ss := by
  have := h.alive_take hfull 0
  simp only [List.take_zero, FlatState.run, List.drop_zero] at this
  have hx : x ∈ (FlatState.initial : FlatState V E).alive := Finset.mem_univ x
  rw [this, List.mem_toFinset] at hx
  exact List.mem_reverse.mpr hx

end Alive

section Boundary
omit [DecidableEq V] [DecidableEq E] in

/-- The reading order begins with the menus of the steps after the first `k`. -/
theorem readingOrder_take_suffix (ss : List (EulerStep V E)) (k : ℕ) :
    (readingOrder ss).take (suffixLen ss k) = ((ss.drop k).flatMap EulerStep.menu).reverse := by
  have key : ss.flatMap EulerStep.menu =
      (ss.take k).flatMap EulerStep.menu ++ (ss.drop k).flatMap EulerStep.menu := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [readingOrder, key, List.reverse_append]
  exact List.take_left' List.length_reverse
omit [DecidableEq V] [DecidableEq E] in

theorem suffixLen_succ (ss : List (EulerStep V E)) {k : ℕ} (hk : k < ss.length) :
    suffixLen ss k = (ss[k]'hk).menu.length + suffixLen ss (k + 1) := by
  unfold suffixLen
  rw [List.drop_eq_getElem_cons hk, List.flatMap_cons, List.length_append]
omit [DecidableEq V] [DecidableEq E] in

theorem menu_length_le (t : EulerStep V E) : t.menu.length ≤ 2 := by
  cases t <;> simp [EulerStep.menu]
omit [DecidableEq V] [DecidableEq E] in

theorem suffixLen_zero (ss : List (EulerStep V E)) :
    suffixLen ss 0 = (readingOrder ss).length := by
  simp [suffixLen, readingOrder]

omit [DecidableEq V] [DecidableEq E] in
theorem suffixLen_length (ss : List (EulerStep V E)) : suffixLen ss ss.length = 0 := by
  simp [suffixLen]

omit [DecidableEq V] [DecidableEq E] in
theorem suffixLen_succ_le (ss : List (EulerStep V E)) (m : ℕ) :
    suffixLen ss (m + 1) ≤ suffixLen ss m := by
  by_cases hm : m < ss.length
  · rw [suffixLen_succ ss hm]
    omega
  · have : suffixLen ss (m + 1) = 0 := by
      unfold suffixLen
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
    omega

omit [DecidableEq V] [DecidableEq E] in
theorem suffixLen_antitone (ss : List (EulerStep V E)) {k k' : ℕ} (h : k ≤ k') :
    suffixLen ss k' ≤ suffixLen ss k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (suffixLen_succ_le ss (k + d)).trans (ih (by omega))

/-- An antitone predicate selects an initial segment of `0, …, N-1`. -/
theorem filter_range_of_antitone (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k k', k ≤ k' → P k' → P k) (N : ℕ) :
    (List.range N).filter (fun k => decide (P k)) =
      List.range ((List.range N).filter (fun k => decide (P k))).length := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hN : P N
    · have hall : (List.range N).filter (fun k => decide (P k)) = List.range N :=
        List.filter_eq_self.mpr fun k hk => by
          simpa using hP k N (List.mem_range.mp hk).le hN
      simp [hN, hall, List.range_succ]
    · rw [show List.filter (fun k => decide (P k)) [N] = [] by simp [hN], List.append_nil]
      exact ih

/-- The boundary of the position `p`: the number of steps before the step whose menu contains
the `p`-th variable of the reading order. -/
def boundaryOf (ss : List (EulerStep V E)) (p : ℕ) : ℕ :=
  ((List.range ss.length).filter fun k => decide (p < suffixLen ss (k + 1))).length

omit [DecidableEq V] [DecidableEq E] in
/-- At the boundary of a position, the later menus contain the position, and the menus after the
next step do not. -/
theorem boundaryOf_spec (ss : List (EulerStep V E)) {p : ℕ} (hp : p < (readingOrder ss).length) :
    p < suffixLen ss (boundaryOf ss p) ∧ boundaryOf ss p < ss.length ∧
      suffixLen ss (boundaryOf ss p + 1) ≤ p := by
  generalize hK : boundaryOf ss p = K
  unfold boundaryOf at hK
  have hanti : ∀ k k', k ≤ k' → p < suffixLen ss (k' + 1) → p < suffixLen ss (k + 1) :=
    fun k k' h h' => lt_of_lt_of_le h' (suffixLen_antitone ss (by omega))
  have hseg := filter_range_of_antitone (fun k => p < suffixLen ss (k + 1)) hanti ss.length
  have hmem : ∀ k, k < K ↔ k < ss.length ∧ p < suffixLen ss (k + 1) := by
    intro k
    have h := congrArg (fun l => k ∈ l) hseg
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, eq_iff_iff] at h
    rw [hK] at h
    exact h.symm
  have h1 : p < suffixLen ss K := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0, suffixLen_zero]; exact hp
    · have := ((hmem (K - 1)).mp (by omega)).2
      rwa [Nat.sub_add_cancel hpos] at this
  have hKle : K ≤ ss.length := by
    rw [← hK]
    exact (List.length_filter_le _ _).trans (by simp)
  have h2 : K < ss.length := by
    by_contra hge
    have : K = ss.length := by omega
    rw [this, suffixLen_length] at h1
    omega
  refine ⟨h1, h2, ?_⟩
  by_contra hlt
  have := (hmem K).mpr ⟨h2, by omega⟩
  omega

/-- The variables still unread at the boundary of position `p`: the rest of its menu. -/
def unreadAt (ss : List (EulerStep V E)) (p : ℕ) : List V :=
  ((readingOrder ss).take (suffixLen ss (boundaryOf ss p))).drop (p + 1)

omit [DecidableEq V] [DecidableEq E] in
theorem unreadAt_length_le (ss : List (EulerStep V E)) {p : ℕ}
    (hp : p < (readingOrder ss).length) : (unreadAt ss p).length ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := boundaryOf_spec ss hp
  have := suffixLen_succ ss h2
  have := menu_length_le (ss[boundaryOf ss p]'h2)
  simp only [unreadAt, List.length_drop, List.length_take]
  omega

omit [DecidableEq V] [DecidableEq E] in
theorem take_append_unreadAt (ss : List (EulerStep V E)) {p : ℕ}
    (hp : p < (readingOrder ss).length) :
    (readingOrder ss).take (p + 1) ++ unreadAt ss p =
      ((ss.drop (boundaryOf ss p)).flatMap EulerStep.menu).reverse := by
  obtain ⟨h1, -, -⟩ := boundaryOf_spec ss hp
  rw [← readingOrder_take_suffix, unreadAt]
  have h := List.take_append_drop (p + 1)
    ((readingOrder ss).take (suffixLen ss (boundaryOf ss p)))
  rw [List.take_take, min_eq_left (by omega)] at h
  exact h

end Boundary

end SymPlGH.Paper.RealHadamard
