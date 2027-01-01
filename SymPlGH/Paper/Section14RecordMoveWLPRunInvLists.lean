module

public import SymPlGH.Paper.Section14RecordMoveWLPLetters

/-!
# Lists of keyed entries (proof of Lemma 14.23, the unshaded doubled leaf)

The move at a doubled leaf reads the trees of some vertices and the stretches of some edges by their darts
(`List.lookup`) and keeps the other entries. The entries looked up at distinct darts, with the entries at the
other darts, are among the entries of the list (`subperm_lookups_filter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

theorem lookup_cons_ne {β : Type} {a k : ℕ} {b : β} (l : List (ℕ × β)) (h : k ≠ a) :
    ((a, b) :: l).lookup k = l.lookup k := by
  have e : (k == a) = false := by simpa using h
  simp [List.lookup, e]

theorem lookup_cons_self {β : Type} {a : ℕ} {b : β} (l : List (ℕ × β)) : ((a, b) :: l).lookup a = some b := by
  simp [List.lookup]

theorem mem_of_lookup_eq_some {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx; rw [lookup_cons_self] at h; cases h; exact List.mem_cons_self
    · rw [lookup_cons_ne l hx] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem lookup_isSome_of_mem {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, (a, b) ∈ l → (l.lookup a).isSome
  | [], _, _, h => by simp at h
  | (x, y) :: l, a, b, h => by
    by_cases hx : a = x
    · subst hx; rw [lookup_cons_self]; rfl
    · rw [lookup_cons_ne l hx]
      rcases List.mem_cons.mp h with h | h
      · exact absurd (Prod.mk.inj h).1 hx
      · exact lookup_isSome_of_mem h

theorem filter_sublist_of_imp {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).Sublist (l.filter q)
  | [] => List.Sublist.slnil
  | x :: l => by
    rw [List.filter_cons, List.filter_cons]
    by_cases hp : p x = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h x hp))]
      exact (filter_sublist_of_imp h l).cons_cons x
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
      split
      · exact (filter_sublist_of_imp h l).cons x
      · exact filter_sublist_of_imp h l

/-- **The entries looked up at distinct keys, and the entries at the other keys, are among the entries.** -/
theorem subperm_lookups_filter {β : Type} :
    ∀ (l : List (ℕ × β)) (ks : List ℕ), ks.Nodup →
      (ks.filterMap (fun k => l.lookup k) ++ (l.filter fun p => !decide (p.1 ∈ ks)).map Prod.snd).Subperm
        (l.map Prod.snd)
  | [], ks, _ => by
    have : ks.filterMap (fun k => ([] : List (ℕ × β)).lookup k) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro k _; rfl
    simp
  | (a, b) :: l, ks, hks => by
    by_cases ha : a ∈ ks
    · obtain ⟨ks₁, ks₂, rfl⟩ := List.append_of_mem ha
      have hnd := hks
      rw [List.nodup_append, List.nodup_cons] at hnd
      obtain ⟨hn₁, ⟨ha₂, hn₂⟩, hdis⟩ := hnd
      have ha₁ : a ∉ ks₁ := fun h => hdis a h a List.mem_cons_self rfl
      have hks' : (ks₁ ++ ks₂).Nodup := by
        rw [List.nodup_append]
        exact ⟨hn₁, hn₂, fun x hx y hy => hdis x hx y (List.mem_cons_of_mem _ hy)⟩
      have ih := subperm_lookups_filter l (ks₁ ++ ks₂) hks'
      have e₁ : ks₁.filterMap (fun k => ((a, b) :: l).lookup k) = ks₁.filterMap (fun k => l.lookup k) :=
        List.filterMap_congr rfl fun k hk => lookup_cons_ne l (fun e => ha₁ (e ▸ hk))
      have e₂ : ks₂.filterMap (fun k => ((a, b) :: l).lookup k) = ks₂.filterMap (fun k => l.lookup k) :=
        List.filterMap_congr rfl fun k hk => lookup_cons_ne l (fun e => ha₂ (e ▸ hk))
      have e₃ : ((a, b) :: l).filter (fun p => !decide (p.1 ∈ ks₁ ++ a :: ks₂)) =
          l.filter (fun p => !decide (p.1 ∈ ks₁ ++ a :: ks₂)) := by
        simp
      have hsub : (l.filter fun p => !decide (p.1 ∈ ks₁ ++ a :: ks₂)).Sublist
          (l.filter fun p => !decide (p.1 ∈ ks₁ ++ ks₂)) := by
        apply filter_sublist_of_imp
        simp only [List.mem_append, List.mem_cons, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
          not_or]
        intro x h; exact ⟨h.1, h.2.2⟩
      rw [List.filterMap_append, List.filterMap_cons, lookup_cons_self, e₁, e₂, e₃, List.map_cons]
      have step : (ks₁.filterMap (fun k => l.lookup k) ++ b :: ks₂.filterMap (fun k => l.lookup k) ++
          (l.filter fun p => !decide (p.1 ∈ ks₁ ++ a :: ks₂)).map Prod.snd).Perm
          (b :: ((ks₁ ++ ks₂).filterMap (fun k => l.lookup k) ++
            (l.filter fun p => !decide (p.1 ∈ ks₁ ++ a :: ks₂)).map Prod.snd)) := by
        rw [List.filterMap_append, List.append_assoc, List.append_assoc]
        exact List.perm_middle
      exact step.subperm.trans ((List.subperm_cons b).2
        (((List.Sublist.append_left (hsub.map _) _).subperm).trans ih))
    · have e₁ : ks.filterMap (fun k => ((a, b) :: l).lookup k) = ks.filterMap (fun k => l.lookup k) :=
        List.filterMap_congr rfl fun k hk => lookup_cons_ne l (fun e => ha (e ▸ hk))
      have ih := subperm_lookups_filter l ks hks
      rw [e₁, List.filter_cons, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using ha)), List.map_cons, List.map_cons]
      exact (List.perm_middle.subperm).trans ((List.subperm_cons b).2 ih)

/-- The entries looked up at distinct keys are among the entries. -/
theorem subperm_lookups {β : Type} (l : List (ℕ × β)) (ks : List ℕ) (hks : ks.Nodup) :
    (ks.filterMap fun k => l.lookup k).Subperm (l.map Prod.snd) :=
  ((List.sublist_append_left _ _).subperm).trans (subperm_lookups_filter l ks hks)

/-- Looking up with a default `[]` at every key and joining is joining the entries found. -/
theorem flatMap_lookup_getD {β : Type} (l : List (ℕ × List β)) (ks : List ℕ) :
    ks.flatMap (fun k => (l.lookup k).getD []) = (ks.filterMap fun k => l.lookup k).flatten := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons, List.filterMap_cons, ih]
    cases l.lookup k <;> simp

/-- A joined list changed at one entry of a list without repetitions. -/
theorem flatMap_ite_perm {α β : Type} [DecidableEq α] (ks : List α) (hks : ks.Nodup) (x : α) (A : α → List β)
    (B : List β) :
    (ks.flatMap fun i => if i = x then A i ++ B else A i).Perm (ks.flatMap A ++ if x ∈ ks then B else []) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hks
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hk : k = x
    · subst hk
      have e : (ks.flatMap fun i => if i = k then A i ++ B else A i) = ks.flatMap A :=
        List.flatMap_congr fun i hi => ite_eq_right_of_eq_false _ _ (eq_false fun (e : i = k) => hks.1 (e ▸ hi))
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), e, ite_eq_left_of_eq_true _ _ (eq_true List.mem_cons_self), List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), List.append_assoc]
      refine List.Perm.append_left _ ((ih hks.2).trans ?_)
      by_cases hx : x ∈ ks
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true (List.mem_cons_of_mem _ hx))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false (by simp [hx, Ne.symm hk]))]

/-- A subpermutation of lists of lists joins to a subpermutation. -/
theorem subperm_flatMap_of_subperm {α β : Type} (f : α → List β) {l₁ l₂ : List α} (h : l₁.Subperm l₂) :
    (l₁.flatMap f).Subperm (l₂.flatMap f) := by
  obtain ⟨l, hp, hs⟩ := h
  exact ⟨l.flatMap f, hp.flatMap_right f, hs.flatMap f⟩

/-- A subpermutation of a list without repetitions has none. -/
theorem nodup_of_subperm {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂) (hn : l₂.Nodup) : l₁.Nodup := by
  obtain ⟨l, hp, hs⟩ := h
  exact hp.nodup_iff.mp (hn.sublist hs)

theorem not_mem_keys_of_nodup {β : Type} {a : ℕ} {b : β} {l : List (ℕ × β)} (h : (((a, b) :: l).map Prod.fst).Nodup) :
    a ∉ l.map Prod.fst := by
  simp only [List.map_cons, List.nodup_cons] at h; exact h.1

/-- **With distinct keys, the entries looked up at distinct keys and the entries at the other keys are the
entries.** -/
theorem perm_lookups_filter {β : Type} :
    ∀ (l : List (ℕ × β)), (l.map Prod.fst).Nodup → ∀ (ks : List ℕ), ks.Nodup →
      (ks.filterMap (fun k => l.lookup k) ++ (l.filter fun p => !decide (p.1 ∈ ks)).map Prod.snd).Perm
        (l.map Prod.snd)
  | [], _, ks, _ => by
    have : ks.filterMap (fun k => ([] : List (ℕ × β)).lookup k) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro k _; rfl
    simp
  | (a, b) :: l, hl, ks, hks => by
    have ha' := not_mem_keys_of_nodup hl
    have hl' : (l.map Prod.fst).Nodup := by simp only [List.map_cons, List.nodup_cons] at hl; exact hl.2
    by_cases ha : a ∈ ks
    · obtain ⟨ks₁, ks₂, rfl⟩ := List.append_of_mem ha
      have hnd := hks
      rw [List.nodup_append, List.nodup_cons] at hnd
      obtain ⟨hn₁, ⟨ha₂, hn₂⟩, hdis⟩ := hnd
      have ha₁ : a ∉ ks₁ := fun h => hdis a h a List.mem_cons_self rfl
      have hks' : (ks₁ ++ ks₂).Nodup := by
        rw [List.nodup_append]
        exact ⟨hn₁, hn₂, fun x hx y hy => hdis x hx y (List.mem_cons_of_mem _ hy)⟩
      have ih := perm_lookups_filter l hl' (ks₁ ++ ks₂) hks'
      have e₁ : ks₁.filterMap (fun k => ((a, b) :: l).lookup k) = ks₁.filterMap (fun k => l.lookup k) :=
        List.filterMap_congr rfl fun k hk => lookup_cons_ne l (fun e => ha₁ (e ▸ hk))
      have e₂ : ks₂.filterMap (fun k => ((a, b) :: l).lookup k) = ks₂.filterMap (fun k => l.lookup k) :=
        List.filterMap_congr rfl fun k hk => lookup_cons_ne l (fun e => ha₂ (e ▸ hk))
      have e₃ : ((a, b) :: l).filter (fun p => !decide (p.1 ∈ ks₁ ++ a :: ks₂)) =
          l.filter (fun p => !decide (p.1 ∈ ks₁ ++ ks₂)) := by
        rw [List.filter_cons, ite_eq_right_of_eq_false _ _ (by simp)]
        refine List.filter_congr fun x hx => ?_
        have hxa : x.1 ≠ a := fun e => ha' (e ▸ List.mem_map_of_mem hx)
        simp [hxa]
      rw [List.filterMap_append, List.filterMap_cons, lookup_cons_self, e₁, e₂, e₃, List.map_cons]
      have step : (ks₁.filterMap (fun k => l.lookup k) ++ b :: ks₂.filterMap (fun k => l.lookup k) ++
          (l.filter fun p => !decide (p.1 ∈ ks₁ ++ ks₂)).map Prod.snd).Perm
          (b :: ((ks₁ ++ ks₂).filterMap (fun k => l.lookup k) ++
            (l.filter fun p => !decide (p.1 ∈ ks₁ ++ ks₂)).map Prod.snd)) := by
        rw [List.filterMap_append, List.append_assoc, List.append_assoc]
        exact List.perm_middle
      exact step.trans (ih.cons b)
    · have e₁ : ks.filterMap (fun k => ((a, b) :: l).lookup k) = ks.filterMap (fun k => l.lookup k) :=
        List.filterMap_congr rfl fun k hk => lookup_cons_ne l (fun e => ha (e ▸ hk))
      have ih := perm_lookups_filter l hl' ks hks
      rw [e₁, List.filter_cons, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using ha)), List.map_cons,
        List.map_cons]
      exact List.perm_middle.trans (ih.cons b)

/-- With distinct keys all among distinct looked-up keys, the entries looked up are the entries. -/
theorem perm_lookups {β : Type} (l : List (ℕ × β)) (hl : (l.map Prod.fst).Nodup) (ks : List ℕ) (hks : ks.Nodup)
    (hall : ∀ p ∈ l, p.1 ∈ ks) : (ks.filterMap fun k => l.lookup k).Perm (l.map Prod.snd) := by
  have := perm_lookups_filter l hl ks hks
  have e : (l.filter fun p => !decide (p.1 ∈ ks)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [hall p hp]
  rw [e] at this; simpa using this

/-- The sum of a function over a subpermutation is at most its sum over the list. -/
theorem sum_le_of_subperm {α : Type} (f : α → ℕ) {l₁ l₂ : List α} (h : l₁.Subperm l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  obtain ⟨l, hp, hs⟩ := h
  rw [← (hp.map f).sum_eq]
  exact (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

end SymPlGH.Paper.Section14Record
