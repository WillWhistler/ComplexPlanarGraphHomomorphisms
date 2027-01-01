module

public import SymPlGH.Geometry.PlaneTreeWalk

/-!
# The walk of a spanning tree: replay and the final state

Lemmas 15.7 and 17.22 and Section 13.

For a contour walk `W` of a spanning tree (no repeated dart, closed under the mate, the host of
each dart determined by the previous dart, the tree word reducing to the empty stack), the
printed steps replay from the root to the state `stateOf W` (`walkRunOn_steps`); in that state
the stack is the root alone (`stack_stateOf_final`), the first visits are exactly one dart of
each tree edge (`mem_fresh_iff`, `fresh_exclusive`, `fresh_or_mate`), half of the tree darts
(`two_mul_length_fresh`), and the legs read in a cap order of the off-tree word are removed in
adjacent pairs (`capRun_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry.TreeWalk

variable {D : Type} [DecidableEq D] {p : D → D} {t : D → Bool} {hst : D → VertexCode}
  {ed : D → ℕ} {r0 : VertexCode}

/-! ## Positions in a word without repetitions -/

/-- An element lies in the prefix before `y` exactly when it comes earlier. -/
theorem mem_prefix_iff {W a b : List D} {y z : D} (hW : W.Nodup) (hs : W = a ++ y :: b) : z ∈ a ↔ W.idxOf z < W.idxOf y := by
  have hy : y ∉ a := by
    intro h
    rw [hs, List.nodup_append] at hW
    exact hW.2.2 y h y List.mem_cons_self rfl
  have hiy : W.idxOf y = a.length := by
    rw [hs, List.idxOf_append_of_notMem hy]
    simp
  rw [hiy]
  constructor
  · intro h
    rw [hs, List.idxOf_append_of_mem h]
    exact List.idxOf_lt_length_of_mem h
  · intro h
    by_contra hn
    rw [hs, List.idxOf_append_of_notMem hn] at h
    omega

/-- Distinct elements have distinct indices. -/
theorem idxOf_ne {W : List D} {y z : D} (hy : y ∈ W) (hne : y ≠ z) : W.idxOf y ≠ W.idxOf z :=
  fun e => hne ((List.idxOf_inj hy).mp e)

omit [DecidableEq D] in
/-- Every member of a list splits it into a part before, the member, and a part after. -/
theorem exists_split {W : List D} {y : D} (hy : y ∈ W) : ∃ a b, W = a ++ y :: b :=
  List.append_of_mem hy

/-! ## First visits -/

/-- An element lies in the fresh list exactly when it occurs in the word, is marked by `t`, and its
    partner occurs neither before it in the word nor in the accumulator. -/
theorem mem_freshAux_iff (y : D) : ∀ (acc w : List D),
    y ∈ freshAux p t acc w ↔ ∃ a b, w = a ++ y :: b ∧ t y = true ∧ p y ∉ a.reverse ++ acc
  | acc, [] => by simp [freshAux]
  | acc, x :: w => by
    simp only [freshAux, List.mem_append]
    rw [mem_freshAux_iff y (x :: acc) w]
    constructor
    · rintro (h | ⟨a, b, hw, ht', hp'⟩)
      · split_ifs at h with hc
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨[], w, rfl, hc.1, by simpa using hc.2⟩
        · simp at h
      · refine ⟨x :: a, b, by rw [hw]; rfl, ht', ?_⟩
        simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_cons,
          not_or] at hp' ⊢
        tauto
    · rintro ⟨a, b, hw, ht', hp'⟩
      cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        left
        simp [ht', by simpa using hp']
      | cons c a =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        right
        refine ⟨a, b, rfl, ht', ?_⟩
        simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_cons,
          not_or] at hp' ⊢
        tauto

/-- The fresh list is a sublist. -/
theorem freshAux_sublist : ∀ (acc w : List D), (freshAux p t acc w).Sublist w
  | _, [] => List.Sublist.slnil
  | acc, x :: w => by
    simp only [freshAux]
    split_ifs
    · exact (freshAux_sublist (x :: acc) w).cons_cons x
    · exact (freshAux_sublist (x :: acc) w).cons x

section Walk

variable {W : List D} (hp : ∀ x, p (p x) = x) (hfree : ∀ x, p x ≠ x) (ht : ∀ x, t (p x) = t x)
  (hW : W.Nodup) (hcl : ∀ x ∈ W, p x ∈ W) (hred : red p [] (W.filter t) = [])

include hfree hW in
/-- A letter is fresh exactly when it is marked and occurs before its mate. -/
theorem mem_fresh_iff (y : D) :
    y ∈ fresh p t W ↔ y ∈ W ∧ t y = true ∧ W.idxOf y < W.idxOf (p y) := by
  rw [fresh, mem_freshAux_iff]
  constructor
  · rintro ⟨a, b, hs, ht', hp'⟩
    have hy : y ∈ W := by rw [hs]; simp
    refine ⟨hy, ht', ?_⟩
    have h := (mem_prefix_iff (z := p y) hW hs).not.mp (by simpa using hp')
    have := idxOf_ne hy (Ne.symm (hfree y))
    omega
  · rintro ⟨hy, ht', hlt⟩
    obtain ⟨a, b, hs⟩ := exists_split hy
    refine ⟨a, b, hs, ht', ?_⟩
    simp only [List.append_nil, List.mem_reverse]
    rw [mem_prefix_iff (z := p y) hW hs]
    omega

include hp hfree hW in
/-- A fresh letter's mate is not fresh. -/
theorem fresh_exclusive (y : D) (hy : y ∈ fresh p t W) : p y ∉ fresh p t W := by
  intro h
  rw [mem_fresh_iff hfree hW] at hy h
  rw [hp] at h
  omega

include hp hfree ht hW hcl in
/-- Every marked letter or its mate is fresh. -/
theorem fresh_or_mate (y : D) (hy : y ∈ W) (hty : t y = true) :
    y ∈ fresh p t W ∨ p y ∈ fresh p t W := by
  rw [mem_fresh_iff hfree hW, mem_fresh_iff hfree hW, hp, ht]
  have := idxOf_ne hy (Ne.symm (hfree y))
  by_cases h : W.idxOf y < W.idxOf (p y)
  · exact Or.inl ⟨hy, hty, h⟩
  · exact Or.inr ⟨hcl y hy, hty, by omega⟩

include hW in
/-- The fresh darts of the walk are distinct. -/
theorem fresh_nodup : (fresh p t W).Nodup := (freshAux_sublist [] W).nodup hW

include hp hW hred ht in
/-- The top of the reduced stack at a dart of the walk is its mate exactly when the mate was
met. -/
theorem seen_at {u v : List D} {x : D} (hs : W = u ++ x :: v) (htx : t x = true) :
    (red p [] (u.filter t)).head? = some (p x) ↔ p x ∈ u := by
  have hT : W.filter t = u.filter t ++ x :: v.filter t := by
    rw [hs, List.filter_append, List.filter_cons_of_pos htx]
  have hnd : (u.filter t ++ x :: v.filter t).Nodup := hT ▸ hW.filter _
  rw [head_eq_iff_mem hp (u.filter t) (v.filter t) x hnd (hT ▸ hred)]
  rw [List.mem_filter, ht, htx]
  simp

variable (hroot : ∀ x, W.head? = some x → hst x = r0)
  (hchain : ∀ u x y v, W = u ++ x :: y :: v → hst y = if t x then hst (p x) else hst x)

include hroot hchain in
/-- The current host is the vertex below the top of the stack, and the stack is linked. -/
theorem linked_at : ∀ (u : List D) (x : D) (v : List D), W = u ++ x :: v →
    hst x = hostOf p hst r0 (red p [] (u.filter t)) ∧ Linked p hst r0 (red p [] (u.filter t)) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro x v hs
    refine ⟨?_, trivial⟩
    rw [hroot x (by rw [hs]; rfl)]
    rfl
  | append_singleton u y ih =>
    intro x v hs
    obtain ⟨hy, hl⟩ := ih y (x :: v) (by rw [hs]; simp)
    have hxy := hchain u y x v (by rw [hs]; simp)
    rw [List.filter_append, red_append]
    cases hty : t y with
    | false =>
      simp only [hty, Bool.false_eq_true, ↓reduceIte] at hxy
      simp only [List.filter_singleton, hty, Bool.cond_false, red_nil]
      exact ⟨hxy.trans hy, hl⟩
    | true =>
      simp only [hty, ↓reduceIte] at hxy
      simp only [List.filter_singleton, hty, Bool.cond_true, red_cons, red_nil]
      cases hR : red p [] (u.filter t) with
      | nil =>
        rw [hR] at hy
        exact ⟨hxy, hy, trivial⟩
      | cons s R =>
        rw [hR] at hy hl
        by_cases hsy : s = p y
        · simp only [redStep, hsy, ↓reduceIte]
          refine ⟨?_, hl.2⟩
          rw [hxy, ← hsy]
          exact hl.1
        · simp only [redStep, hsy, ↓reduceIte]
          exact ⟨hxy, hy, hl⟩

variable (far : ℕ → VertexCode → Option VertexCode)
  (hfar : ∀ x ∈ W, far (ed x) (hst x) = some (hst (p x)))

include hp ht hW hred hroot hchain hfar in
/-- Running the walk on the steps of a prefix gives the state of that prefix. -/
theorem walkRunOn_steps_aux : ∀ (v u : List D), W = u ++ v →
    walkRunOn far (stateOf p t hst ed r0 u) (stepsAux p t ed u.reverse v) =
      some (stateOf p t hst ed r0 W)
  | [], u, hs => by simp [stepsAux, walkRunOn, hs]
  | x :: v, u, hs => by
    simp only [stepsAux, walkRunOn]
    have hx : x ∈ W := by rw [hs]; simp
    rw [walkStepOn_stateOf far u x (linked_at hroot hchain u x v hs).1
      (fun htx => seen_at hp ht hW hred hs htx) (hfar x hx)]
    simp only [Option.bind_some]
    have := walkRunOn_steps_aux v (u ++ [x]) (by rw [hs]; simp)
    simpa using this

include hp ht hW hred hroot hchain hfar in
/-- **The printed steps replay** from the root to the state of the whole walk. -/
theorem walkRunOn_steps :
    walkRunOn far (WalkState.init r0) (stepsAux p t ed [] W) = some (stateOf p t hst ed r0 W) := by
  have := walkRunOn_steps_aux hp ht hW hred hroot hchain far hfar W [] rfl
  simpa [stateOf_nil] using this

/-- An element of a reduction step is either the new element, when the list does not start with its
    partner, or an element of the old list. -/
theorem mem_redStep {R : List D} {y s : D} (h : s ∈ redStep p R y) :
    (s = y ∧ R.head? ≠ some (p y)) ∨ s ∈ R := by
  cases R with
  | nil =>
    simp only [redStep, List.mem_singleton] at h
    exact Or.inl ⟨h, by simp⟩
  | cons a R =>
    simp only [redStep] at h
    split_ifs at h with hay
    · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact Or.inl ⟨h, by simpa using hay⟩
      · exact Or.inr h

include hp ht hW hred in
/-- The darts on the reduced stack are first visits. -/
theorem red_subset_fresh : ∀ (u v : List D), W = u ++ v →
    ∀ s ∈ red p [] (u.filter t), s ∈ fresh p t u := by
  intro u
  induction u using List.reverseRecOn with
  | nil => intro v _ s hs; simp at hs
  | append_singleton u y ih =>
    intro v hs s hmem
    rw [fresh_concat]
    rw [List.filter_append, red_append] at hmem
    cases hty : t y with
    | false =>
      simp only [List.filter_singleton, hty, Bool.cond_false, red_nil] at hmem
      exact List.mem_append_left _ (ih (y :: v) (by rw [hs]; simp) s hmem)
    | true =>
      simp only [List.filter_singleton, hty, Bool.cond_true, red_cons, red_nil] at hmem
      rcases mem_redStep hmem with ⟨rfl, hne⟩ | h
      · have hseen := seen_at hp ht hW hred (u := u) (v := v) (x := s) (by rw [hs]; simp) hty
        have : p s ∉ u := fun hm => hne (hseen.mpr hm)
        simp [this]
      · exact List.mem_append_left _ (ih (y :: v) (by rw [hs]; simp) s h)

include hred in
/-- The final walk stack is the root alone. -/
theorem stack_stateOf_final : (stateOf p t hst ed r0 W).stack = [r0] := by
  simp [stateOf, hred]

include hp ht hW hred in
/-- The first visits are half of the tree darts. -/
theorem two_mul_length_fresh : 2 * (fresh p t W).length = (W.filter t).length := by
  have key : ∀ (u v : List D), W = u ++ v →
      (red p [] (u.filter t)).length + (u.filter t).length = 2 * (fresh p t u).length := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro v _; simp [fresh, freshAux]
    | append_singleton u y ih =>
      intro v hs
      have h := ih (y :: v) (by rw [hs]; simp)
      rw [fresh_concat, List.filter_append, red_append]
      cases hty : t y with
      | false => simpa [hty] using h
      | true =>
        have hseen := seen_at hp ht hW hred (u := u) (v := v) (x := y) (by rw [hs]; simp) hty
        simp only [List.filter_singleton, hty, Bool.cond_true, red_cons, red_nil, List.length_append,
          List.length_singleton, true_and]
        have hl : (redStep p (red p [] (u.filter t)) y).length + (if p y ∈ u then 2 else 0) =
            (red p [] (u.filter t)).length + 1 := by
          generalize red p [] (u.filter t) = st at hseen
          cases st with
          | nil =>
            have : p y ∉ u := fun hm => by simpa using hseen.mpr hm
            simp [redStep, this]
          | cons s R =>
            by_cases hsy : s = p y
            · have : p y ∈ u := hseen.mp (by rw [hsy]; rfl)
              simp [redStep, hsy, this]
            · have : p y ∉ u := fun hm => hsy (by simpa using hseen.mpr hm)
              simp [redStep, hsy, this]
        split_ifs at hl ⊢ <;> simp_all <;> omega
  have := key W [] (by simp)
  rw [hred] at this
  simpa using this.symm

end Walk

/-! ## Cap orders on the legs -/

section Caps

variable (hp : ∀ x, p (p x) = x) (hedp : ∀ x, ed (p x) = ed x)
  (hed : ∀ x y, ed x = ed y → y = x ∨ y = p x)

omit [DecidableEq D] in
include hedp hed in
/-- A cap step removes an adjacent pair. -/
theorem capStep_map (l r : List D) (a b : D) (hpb : p a = b ∧ p b = a)
    (hnd : (l ++ [a, b] ++ r).Nodup) :
    capStep ((l ++ [a, b] ++ r).map fun x => (ed x, hst x)) (ed a) =
      some ((l ++ r).map fun x => (ed x, hst x)) := by
  have h1 := hnd
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.nodup_append,
    List.nodup_cons, List.mem_cons] at h1
  have hl : ∀ z ∈ l, ed z ≠ ed a := by
    intro z hz e
    rcases hed a z e.symm with h | h
    · exact h1.2.2 z hz a (by simp) h
    · exact h1.2.2 z hz b (by simp) (h.trans hpb.1)
  have hidx : ((l ++ [a, b] ++ r).map fun x => (ed x, hst x)).findIdx
      (fun x => decide (x.1 = ed a)) = l.length := by
    rw [show l ++ [a, b] ++ r = l ++ (a :: b :: r) by simp, List.map_append,
      List.findIdx_append]
    have hf : (l.map fun x => (ed x, hst x)).findIdx (fun x => decide (x.1 = ed a)) =
        (l.map fun x => (ed x, hst x)).length :=
      List.findIdx_eq_length_of_false (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        simpa using hl z hz)
    rw [hf]
    simp [List.findIdx_cons]
  unfold capStep
  simp only [hidx]
  have hget : ((l ++ [a, b] ++ r).map fun x => (ed x, hst x))[l.length + 1]? =
      some (ed b, hst b) := by
    simp
  rw [hget]
  have hb : ed b = ed a := by rw [← hpb.1, hedp]
  simp only [hb, true_and]
  split_ifs with hlt
  swap
  · exact absurd (by simp) hlt
  congr 1
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
    List.nil_append]
  rw [List.eraseIdx_append_of_length_le (by simp), List.eraseIdx_append_of_length_le (by simp)]
  simp

include hp hedp hed in
/-- **A cap order of the off-tree word removes the legs in adjacent pairs.** -/
theorem capRun_map : ∀ (caps w : List D), w.Nodup → CapOrd p w caps →
    capRun (w.map fun x => (ed x, hst x)) (caps.map ed) = some []
  | [], w, _, h => by
    change w = [] at h
    subst h; rfl
  | a :: rest, w, hnd, ⟨⟨l, r, hw⟩, hrest⟩ => by
    have ih := capRun_map rest _ (nodup_removeP w a hnd) hrest
    simp only [List.map_cons, capRun]
    rcases hw with hw | hw
    · subst hw
      rw [removeP_eq l r a (p a) ⟨rfl, hp a⟩ hnd a (Or.inl rfl)] at ih
      rw [capStep_map hedp hed l r a (p a) ⟨rfl, hp a⟩ hnd]
      exact ih
    · subst hw
      rw [removeP_eq l r (p a) a ⟨hp a, rfl⟩ hnd a (Or.inr rfl)] at ih
      rw [← hedp a, capStep_map hedp hed l r (p a) a ⟨hp a, rfl⟩ hnd]
      exact ih

end Caps

end SymPlGH.Geometry.TreeWalk
