module

public import SymPlGH.Paper.Section14RecordSubdivide

/-!
# Lists of darts with two darts inserted after one dart (proof of Lemma 14.11)

A list of darts with the two new darts `u, v` inserted after each occurrence of the dart `a` (`insTwo`), read
cyclically with the dart before each dart (`prevPairs`): the dart before `u` is `a`, the dart before `v` is `u`, and
the dart after `v` has `v` before it where it had `a`. The item lists of a face get two copies of the empty list after
the list of `a` (`insItems`). A relation on the darts with the darts before them and their items holds along the new
list exactly when it holds along the old list, if it holds at the two new darts with the empty list and is unchanged
at the old darts (`forall₂_prevPairs_insTwo_iff`); a list function built from the darts with the darts before them
is unchanged in the same way (`chain_insTwo`). Rotations pass through insertions and projections
(`flatMap_rotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open List

variable {α β γ : Type}

/-- The darts of a list, each with the dart before it, the first with `p`. -/
def prevPairs : α → List α → List (α × α)
  | _, [] => []
  | p, x :: xs => (x, p) :: prevPairs x xs

theorem zip_append_singleton_cons (x : α) : ∀ (l₀ : List α) (p : α),
    (l₀ ++ [x]).zip (p :: l₀) = prevPairs p (l₀ ++ [x])
  | [], p => rfl
  | y :: l₀, p => by
    show (y, p) :: (l₀ ++ [x]).zip (y :: l₀) = (y, p) :: prevPairs y (l₀ ++ [x])
    rw [zip_append_singleton_cons x l₀ y]

theorem zip_rotate_pred (l : List α) (h : l ≠ []) :
    l.zip (l.rotate (l.length - 1)) = prevPairs (l.getLast h) l := by
  have hl := List.dropLast_append_getLast h
  set x := l.getLast h
  set l₀ := l.dropLast
  rw [← hl]
  have : (l₀ ++ [x]).length - 1 = l₀.length := by simp
  rw [this, List.rotate_append_length_eq]
  exact zip_append_singleton_cons x l₀ x

/-- The darts of a list with the darts before them, cyclically, the last dart `g`. -/
theorem zip_rotate_pred' (l : List α) (g : α) (h : l.getLast? = some g) :
    l.zip (l.rotate (l.length - 1)) = prevPairs g l := by
  have hl : l ≠ [] := by rintro rfl; simp at h
  rw [zip_rotate_pred l hl]
  rw [List.getLast?_eq_getLast hl] at h
  cases h
  rfl

/-! ## Rotations -/

theorem flatMap_rotate (g : α → List β) (l : List α) (k : ℕ) :
    ∃ m, (l.rotate k).flatMap g = (l.flatMap g).rotate m := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.length_eq_zero_iff] at h0; subst h0; exact ⟨0, by simp⟩
  · have key : ∀ A B : List α, (B ++ A).flatMap g = ((A ++ B).flatMap g).rotate (A.flatMap g).length := by
      intro A B
      rw [List.flatMap_append, List.flatMap_append, List.rotate_append_length_eq]
    have := key (l.take (k % l.length)) (l.drop (k % l.length))
    rw [List.take_append_drop] at this
    rw [List.rotate_eq_drop_append_take_mod]
    exact ⟨_, this⟩

theorem filterMap_rotate_eq_rotate (g : β → Option α) (l : List β) (k : ℕ) :
    ∃ m, (l.rotate k).filterMap g = (l.filterMap g).rotate m := by
  have e : ∀ l' : List β, l'.filterMap g = l'.flatMap fun x => (g x).toList := by
    intro l'
    induction l' with
    | nil => rfl
    | cons x xs ih => cases hx : g x <;> simp [hx, ih]
  rw [e, e]
  exact flatMap_rotate _ l k

variable [DecidableEq α] (ι : α → β) (a : α) (u v : β)

/-- The list with `u, v` inserted after each occurrence of `a`, read through `ι`. -/
def insTwo (l : List α) : List β := l.flatMap fun x => if x = a then [ι x, u, v] else [ι x]

/-- The item lists with two copies of `z` after the list of each occurrence of `a`. -/
def insItems (z : γ) : List α → List γ → List γ
  | x :: xs, y :: ys => if x = a then y :: z :: z :: insItems z xs ys else y :: insItems z xs ys
  | _, ys => ys

/-- The dart before a dart of the new list, for the dart before it in the old list. -/
def PrevCorr (p : α) (p' : β) : Prop := if p = a then p' = v else p' = ι p

theorem insTwo_cons (x : α) (xs : List α) :
    insTwo ι a u v (x :: xs) = (if x = a then [ι x, u, v] else [ι x]) ++ insTwo ι a u v xs := by
  simp [insTwo]

theorem insTwo_eq_nil (l : List α) : insTwo ι a u v l = [] ↔ l = [] := by
  cases l with
  | nil => simp [insTwo]
  | cons x xs => simp only [insTwo_cons]; split_ifs <;> simp

theorem forall₂_prevPairs_insTwo_iff (z : γ) (Pold : α → α → γ → Prop) (Pnew : β → β → γ → Prop)
    (L : List α)
    (H1 : ∀ w ∈ L, ∀ p ∈ L, ∀ p', PrevCorr ι a v p p' → ∀ y, (Pnew (ι w) p' y ↔ Pold w p y))
    (H2 : Pnew u (ι a) z) (H3 : Pnew v u z) :
    ∀ (l : List α), l ⊆ L → ∀ p ∈ L, ∀ p', PrevCorr ι a v p p' → ∀ its : List γ,
      (List.Forall₂ (fun ww y => Pold ww.1 ww.2 y) (prevPairs p l) its ↔
        List.Forall₂ (fun ww y => Pnew ww.1 ww.2 y) (prevPairs p' (insTwo ι a u v l))
          (insItems a z l its))
  := by
  intro l
  induction l with
  | nil => intro _ p _ p' _ its; simp [prevPairs, insTwo, insItems]
  | cons x xs ih =>
    intro hsub p hp p' hc its
    have hx : x ∈ L := hsub (by simp)
    have hxs : xs ⊆ L := fun w hw => hsub (by simp [hw])
    cases its with
    | nil =>
      simp only [insTwo_cons, insItems]
      split_ifs <;> simp [prevPairs]
    | cons y ys =>
      by_cases hxa : x = a
      · rw [insTwo_cons, if_pos hxa]
        simp only [insItems, if_pos hxa]
        subst hxa
        have ih' := ih hxs x hx v (by simp [PrevCorr]) ys
        simp only [insItems, prevPairs, List.cons_append, List.nil_append,
          List.forall₂_cons, ih', H1 x hx p hp p' hc y]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, H2, H3, h2⟩
        · rintro ⟨h1, -, -, h2⟩; exact ⟨h1, h2⟩
      · have ih' := ih hxs x hx (ι x) (by simp [PrevCorr, hxa]) ys
        simp only [insTwo_cons, if_neg hxa, insItems, prevPairs, List.cons_append, List.nil_append,
          List.forall₂_cons, ih', H1 x hx p hp p' hc y]

theorem getLast?_insTwo (l : List α) : ∀ (g : α), l.getLast? = some g →
    ∃ g', (insTwo ι a u v l).getLast? = some g' ∧ PrevCorr ι a v g g' := by
  induction l with
  | nil => intro g h; simp at h
  | cons x xs ih =>
    intro g h
    rw [insTwo_cons, List.getLast?_append]
    cases hxs : xs.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hxs
      subst hxs
      simp only [List.getLast?_singleton, Option.some.injEq] at h
      subst h
      have : insTwo ι a u v [] = [] := rfl
      rw [this]
      by_cases hxa : x = a
      · subst hxa; simp [PrevCorr]
      · simp [PrevCorr, hxa]
    | some g0 =>
      have hg : g = g0 := by
        rw [List.getLast?_cons, hxs] at h; simpa using h.symm
      subst hg
      obtain ⟨g', h1, h2⟩ := ih g hxs
      exact ⟨g', by rw [h1]; rfl, h2⟩

/-- **A relation along the darts of a cyclic list with the darts before them**, after the insertion. -/
theorem forall₂_zip_rotate_insTwo_iff (z : γ) (Pold : α → α → γ → Prop) (Pnew : β → β → γ → Prop)
    (l : List α)
    (H1 : ∀ w ∈ l, ∀ p ∈ l, ∀ p', PrevCorr ι a v p p' → ∀ y, (Pnew (ι w) p' y ↔ Pold w p y))
    (H2 : Pnew u (ι a) z) (H3 : Pnew v u z) (its : List γ) :
    List.Forall₂ (fun ww y => Pold ww.1 ww.2 y) (l.zip (l.rotate (l.length - 1))) its ↔
      List.Forall₂ (fun ww y => Pnew ww.1 ww.2 y)
        ((insTwo ι a u v l).zip ((insTwo ι a u v l).rotate ((insTwo ι a u v l).length - 1)))
        (insItems a z l its) := by
  cases hg : l.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hg
    subst hg; simp [insTwo, insItems]
  | some g =>
    obtain ⟨g', h1, h2⟩ := getLast?_insTwo ι a u v l g hg
    rw [zip_rotate_pred' l g hg, zip_rotate_pred' _ g' h1]
    exact forall₂_prevPairs_insTwo_iff ι a u v z Pold Pnew l H1 H2 H3 l (fun _ h => h) _
      (List.mem_of_getLast? hg) _ h2 its

/-- The chain of a list function built dart by dart from the darts and the darts before them (the form of
`Deco.chain`). -/
def chainOf {δ : Type} (E : δ → δ → List γ) : δ → List δ → List γ
  | _, [] => []
  | p, w :: ws => chainOf E w ws ++ E w p

theorem chainOf_insTwo (Eold : α → α → List γ) (Enew : β → β → List γ) (L : List α)
    (H1 : ∀ w ∈ L, ∀ p ∈ L, ∀ p', PrevCorr ι a v p p' → Enew (ι w) p' = Eold w p)
    (H2 : Enew u (ι a) = []) (H3 : Enew v u = []) :
    ∀ (l : List α), l ⊆ L → ∀ p ∈ L, ∀ p', PrevCorr ι a v p p' →
      chainOf Enew p' (insTwo ι a u v l) = chainOf Eold p l
  := by
  intro l
  induction l with
  | nil => intro _ _ _ _ _; simp [chainOf, insTwo]
  | cons x xs ih =>
    intro hsub p hp p' hc
    have hx : x ∈ L := hsub (by simp)
    have hxs : xs ⊆ L := fun w hw => hsub (by simp [hw])
    by_cases hxa : x = a
    · rw [insTwo_cons, if_pos hxa]
      subst hxa
      have ih' := ih hxs x hx v (by simp [PrevCorr])
      simp only [List.cons_append, List.nil_append, chainOf, ih', H2, H3,
        H1 x hx p hp p' hc, List.append_nil]
    · have ih' := ih hxs x hx (ι x) (by simp [PrevCorr, hxa])
      simp only [insTwo_cons, if_neg hxa, List.cons_append, List.nil_append, chainOf, ih',
        H1 x hx p hp p' hc]

/-- **The chain of a cyclic list** read from its last dart, after the insertion. -/
theorem chainOf_last_insTwo (Eold : α → α → List γ) (Enew : β → β → List γ) (l : List α)
    (H1 : ∀ w ∈ l, ∀ p ∈ l, ∀ p', PrevCorr ι a v p p' → Enew (ι w) p' = Eold w p)
    (H2 : Enew u (ι a) = []) (H3 : Enew v u = []) :
    (match (insTwo ι a u v l).getLast? with
      | none => []
      | some g => chainOf Enew g (insTwo ι a u v l)) =
    (match l.getLast? with
      | none => []
      | some g => chainOf Eold g l) := by
  cases hg : l.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff] at hg
    subst hg; simp [insTwo]
  | some g =>
    obtain ⟨g', h1, h2⟩ := getLast?_insTwo ι a u v l g hg
    rw [h1]
    exact chainOf_insTwo ι a u v Eold Enew l H1 H2 H3 l (fun _ h => h) _ (List.mem_of_getLast? hg) _ h2

theorem filterMap_insTwo (π : β → Option α) (hι : ∀ x, π (ι x) = some x) (hu : π u = none) (hv : π v = none)
    (l : List α) : (insTwo ι a u v l).filterMap π = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [insTwo_cons, List.filterMap_append, ih]
    split_ifs <;> simp [hι, hu, hv]

/-- **A rotation of the old list gives a rotation of the new list, and conversely.** -/
theorem insTwo_rotate_iff (π : β → Option α) (hι : ∀ x, π (ι x) = some x) (hu : π u = none)
    (hv : π v = none) (ds D : List α) :
    (∃ k, ds = D.rotate k) ↔ ∃ k, insTwo ι a u v ds = (insTwo ι a u v D).rotate k := by
  constructor
  · rintro ⟨k, rfl⟩
    exact flatMap_rotate _ D k
  · rintro ⟨k, hk⟩
    have := congrArg (List.filterMap π) hk
    rw [filterMap_insTwo ι a u v π hι hu hv] at this
    obtain ⟨m, hm⟩ := filterMap_rotate_eq_rotate π (insTwo ι a u v D) k
    rw [hm, filterMap_insTwo ι a u v π hι hu hv] at this
    exact ⟨m, this⟩

end SymPlGH.Paper.Section14Record
