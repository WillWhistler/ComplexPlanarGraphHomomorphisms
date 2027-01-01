module

public import Mathlib.Data.List.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Places in a list and in its filter

The `j`-th element of `l.filter p` is the element at a place `k` of `l` that satisfies `p`, with `j` the number of
places before `k` that satisfy it (`getElem?_filter_iff`). Two lists with the same pattern of `p` have their
filtered elements at the same places (`filter_place_of_pattern`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

theorem getElem?_filter_iff {α : Type} (p : α → Bool) :
    ∀ (l : List α) (j : ℕ) (a : α),
      (l.filter p)[j]? = some a ↔ ∃ k, l[k]? = some a ∧ p a = true ∧ (l.take k).countP p = j
  | [], j, a => by simp
  | x :: l, j, a => by
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨0, rfl, hx, by simp⟩
        · rintro ⟨k, hk, hp, hc⟩
          cases k with
          | zero => simpa using hk
          | succ k => simp [List.take_succ_cons, hx] at hc
      | succ j =>
        simp only [List.getElem?_cons_succ]
        rw [getElem?_filter_iff p l j a]
        constructor
        · rintro ⟨k, hk, hp, hc⟩
          exact ⟨k + 1, by simpa using hk, hp, by simp [List.take_succ_cons, hx, hc]⟩
        · rintro ⟨k, hk, hp, hc⟩
          cases k with
          | zero => simp at hc
          | succ k =>
            refine ⟨k, by simpa using hk, hp, ?_⟩
            simpa [List.take_succ_cons, hx] using hc
    · rw [List.filter_cons_of_neg hx, getElem?_filter_iff p l j a]
      constructor
      · rintro ⟨k, hk, hp, hc⟩
        exact ⟨k + 1, by simpa using hk, hp, by simp [List.take_succ_cons, hx, hc]⟩
      · rintro ⟨k, hk, hp, hc⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk; exact absurd hp hx
        | succ k =>
          refine ⟨k, by simpa using hk, hp, ?_⟩
          simpa [List.take_succ_cons, hx] using hc

theorem countP_take_of_map_eq {α β : Type} {l₁ : List α} {l₂ : List β} {p₁ : α → Bool} {p₂ : β → Bool}
    (h : l₁.map p₁ = l₂.map p₂) (k : ℕ) : (l₁.take k).countP p₁ = (l₂.take k).countP p₂ := by
  have e : (l₁.take k).map p₁ = (l₂.take k).map p₂ := by rw [List.map_take, List.map_take, h]
  have e' : ((l₁.take k).map p₁).countP id = ((l₂.take k).map p₂).countP id := by rw [e]
  rw [List.countP_map, List.countP_map] at e'
  exact e'

/-- **Two lists with the same pattern have their places in step**: the element at the place `k` of the first,
satisfying its test, is its `j`-th filtered element, and the element at the place `k` of the second satisfies its
test and is its `j`-th filtered element. -/
theorem filter_place_of_pattern {α β : Type} {l₁ : List α} {l₂ : List β} {p₁ : α → Bool} {p₂ : β → Bool}
    (h : l₁.map p₁ = l₂.map p₂) {k : ℕ} {a : α} (ha : l₁[k]? = some a) (hp : p₁ a = true) :
    ∃ b, l₂[k]? = some b ∧ p₂ b = true ∧ (l₁.filter p₁)[(l₁.take k).countP p₁]? = some a ∧
      (l₂.filter p₂)[(l₁.take k).countP p₁]? = some b := by
  have hk : k < l₁.length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at ha; cases ha
  have hl : l₁.length = l₂.length := by simpa using congrArg List.length h
  obtain ⟨b, hb⟩ : ∃ b, l₂[k]? = some b := ⟨l₂[k]'(by omega), List.getElem?_eq_getElem _⟩
  have hpb : p₂ b = true := by
    have e := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_map, ha, hb, Option.map_some, Option.some.injEq] at e
    rw [← e, hp]
  refine ⟨b, hb, hpb, (getElem?_filter_iff p₁ l₁ _ a).mpr ⟨k, ha, hp, rfl⟩,
    (getElem?_filter_iff p₂ l₂ _ b).mpr ⟨k, hb, hpb, (countP_take_of_map_eq h k).symm⟩⟩

/-- **Two meeting places in step carried along two place-preserving maps**: the lists `T₁, S₁` meet with the same
pattern, and so do `T₂, S₂`; the kept elements of `T₁` go to those of `T₂` by `f`, those of `S₁` to those of `S₂` by
`g`. Then a kept place `k` of `T₁, S₁` has a place `k'` of `T₂, S₂` holding the images. -/
theorem iface_transfer {α β γ δ ε ζ : Type} {T₁ : List α} {S₁ : List β} {T₂ : List (γ × ε)} {S₂ : List (δ × ζ)}
    {p₁ : α → Bool} {q₁ : β → Bool} {p₂ : γ × ε → Bool} {q₂ : δ × ζ → Bool} (f : α → γ) (g : β → δ)
    (h₁ : T₁.map p₁ = S₁.map q₁) (h₂ : T₂.map p₂ = S₂.map q₂)
    (hf : (T₁.filter p₁).map f = (T₂.filter p₂).map Prod.fst) (hg : (S₁.filter q₁).map g = (S₂.filter q₂).map Prod.fst)
    {k : ℕ} {t : α} {s : β} (ht : T₁[k]? = some t) (hs : S₁[k]? = some s) (hp : p₁ t = true) :
    ∃ (k' : ℕ) (e : ε) (z : ζ), T₂[k']? = some (f t, e) ∧ S₂[k']? = some (g s, z) ∧ p₂ (f t, e) = true ∧ q₂ (g s, z) = true := by
  obtain ⟨s', hs', hq, hjt, hjs⟩ := filter_place_of_pattern h₁ ht hp
  rw [hs] at hs'; cases hs'
  set j := (T₁.take k).countP p₁
  -- the `j`-th kept element of `T₂`
  have e1 : ((T₂.filter p₂).map Prod.fst)[j]? = some (f t) := by rw [← hf, List.getElem?_map, hjt]; rfl
  rw [List.getElem?_map] at e1
  obtain ⟨te, hte, hte1⟩ : ∃ te, (T₂.filter p₂)[j]? = some te ∧ te.1 = f t := by
    cases h : (T₂.filter p₂)[j]? with
    | none => rw [h] at e1; cases e1
    | some te => rw [h] at e1; exact ⟨te, rfl, by simpa using e1⟩
  obtain ⟨k', hk', hpk, hck⟩ := (getElem?_filter_iff p₂ T₂ j te).mp hte
  obtain ⟨sz, hsz, hqz, -, hjz⟩ := filter_place_of_pattern h₂ hk' hpk
  rw [hck] at hjz
  have e2 : ((S₂.filter q₂).map Prod.fst)[j]? = some (g s) := by rw [← hg, List.getElem?_map, hjs]; rfl
  rw [List.getElem?_map, hjz] at e2
  simp only [Option.map_some, Option.some.injEq] at e2
  obtain ⟨te1, te2⟩ := te
  obtain ⟨sz1, sz2⟩ := sz
  simp only at hte1 e2
  subst hte1; subst e2
  exact ⟨k', te2, sz2, hk', hsz, hpk, hqz⟩

/-- **The converse transfer**: a kept place `k'` of `T₂, S₂` has a place `k` of `T₁, S₁` whose elements go to those at
`k'`. -/
theorem iface_back {α β γ δ ε ζ : Type} {T₁ : List α} {S₁ : List β} {T₂ : List (γ × ε)} {S₂ : List (δ × ζ)}
    {p₁ : α → Bool} {q₁ : β → Bool} {p₂ : γ × ε → Bool} {q₂ : δ × ζ → Bool} (f : α → γ) (g : β → δ)
    (h₁ : T₁.map p₁ = S₁.map q₁) (h₂ : T₂.map p₂ = S₂.map q₂)
    (hf : (T₁.filter p₁).map f = (T₂.filter p₂).map Prod.fst) (hg : (S₁.filter q₁).map g = (S₂.filter q₂).map Prod.fst)
    {k' : ℕ} {t : γ × ε} {s : δ × ζ} (ht : T₂[k']? = some t) (hs : S₂[k']? = some s) (hp : p₂ t = true) :
    ∃ (k : ℕ) (a : α) (b : β), T₁[k]? = some a ∧ S₁[k]? = some b ∧ f a = t.1 ∧ g b = s.1 ∧ p₁ a = true ∧
      q₁ b = true := by
  obtain ⟨s', hs', hq, hjt, hjs⟩ := filter_place_of_pattern h₂ ht hp
  rw [hs] at hs'; cases hs'
  set j := (T₂.take k').countP p₂
  have e1 : ((T₁.filter p₁).map f)[j]? = some t.1 := by rw [hf, List.getElem?_map, hjt]; rfl
  rw [List.getElem?_map] at e1
  obtain ⟨a, ha, ha1⟩ : ∃ a, (T₁.filter p₁)[j]? = some a ∧ f a = t.1 := by
    cases h : (T₁.filter p₁)[j]? with
    | none => rw [h] at e1; cases e1
    | some a => rw [h] at e1; exact ⟨a, rfl, by simpa using e1⟩
  obtain ⟨k, hk, hpk, hck⟩ := (getElem?_filter_iff p₁ T₁ j a).mp ha
  obtain ⟨b, hb, hqb, -, hjb⟩ := filter_place_of_pattern h₁ hk hpk
  rw [hck] at hjb
  have e2 : ((S₁.filter q₁).map g)[j]? = some s.1 := by rw [hg, List.getElem?_map, hjs]; rfl
  rw [List.getElem?_map, hjb] at e2
  simp only [Option.map_some, Option.some.injEq] at e2
  exact ⟨k, a, b, hk, hb, ha1, e2, hpk, hqb⟩

end SymPlGH.Paper.Section14Record
