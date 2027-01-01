module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Card
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Sorting a list of distinct elements by their ranks

A list of distinct elements, totally ordered by a strict order, is sorted by listing the element of every rank in
turn, the rank of an element being the number of elements before it in the order (`rankSort`). The ranks of the
elements are the numbers below the length of the list, each once (`rankIn_lt_length`, `rankIn_injOn`,
`exists_rankIn_eq`), so the list sorted by ranks is a permutation of the list (`rankSort_perm`) in increasing order
(`rankSort_pairwise`), and it is the only one: a list of distinct elements in increasing order with the same elements
is it (`rankSort_eq_of_pairwise`). The computation reads only lengths of filters and the first element of a given rank,
never a comparison of two lists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

variable {α : Type} (lt : α → α → Bool)

/-- The rank of an element in a list: the number of elements of the list before it in the order. -/
def rankIn (l : List α) (x : α) : ℕ := (l.filter fun y => lt y x).length

/-- **The list sorted by ranks**: the element of every rank in turn. -/
def rankSort (l : List α) : List α := (List.range l.length).filterMap fun k => l.find? fun x => rankIn lt l x = k

/-- A strict total order on the elements of a list. -/
structure StrictOn (l : List α) : Prop where
  irrefl : ∀ x ∈ l, lt x x = false
  trans : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, lt x y = true → lt y z = true → lt x z = true
  total : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → lt x y = true ∨ lt y x = true

variable {lt}

/-- A strict order on a list is asymmetric on its members. -/
theorem StrictOn.asymm {l : List α} (h : StrictOn lt l) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : lt x y = true) : lt y x = false := by
  by_contra hyx
  have := h.trans x hx y hy x hx hxy (by simpa using hyx)
  rw [h.irrefl x hx] at this
  exact absurd this (by simp)

/-- The rank of a member is below the length. -/
theorem rankIn_lt_length {l : List α} (h : StrictOn lt l) {x : α} (hx : x ∈ l) : rankIn lt l x < l.length := by
  unfold rankIn
  have hlt := List.length_filter_lt_length_iff_exists (p := fun y => lt y x) (l := l)
  exact hlt.mpr ⟨x, hx, by simp [h.irrefl x hx]⟩

/-- Filtering by a weaker predicate gives a larger sublist. -/
theorem filter_sublist_filter_of_imp {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).Sublist (l.filter q) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons, List.filter_cons]
    cases hpa : p a with
    | true =>
      have hq := h a List.mem_cons_self hpa
      simp only [hq, ↓reduceIte]
      exact ih'.cons_cons a
    | false =>
      cases hqa : q a with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'.cons a
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih'

/-- **The rank increases along the order.** -/
theorem rankIn_lt_of_lt {l : List α} (h : StrictOn lt l) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : lt x y = true) : rankIn lt l x < rankIn lt l y := by
  unfold rankIn
  have hsub : (l.filter fun z => lt z x).Sublist (l.filter fun z => lt z y) := by
    exact filter_sublist_filter_of_imp fun z hz hzx => h.trans z hz x hx y hy hzx hxy
  have hne : (l.filter fun z => lt z x).length ≠ (l.filter fun z => lt z y).length := by
    intro heq
    have := hsub.eq_of_length heq
    have hxin : x ∈ l.filter fun z => lt z y := List.mem_filter.mpr ⟨hx, hxy⟩
    rw [← this] at hxin
    have := (List.mem_filter.mp hxin).2
    rw [h.irrefl x hx] at this
    exact absurd this (by simp)
  exact lt_of_le_of_ne hsub.length_le hne

/-- **Distinct elements have distinct ranks.** -/
theorem rankIn_injOn {l : List α} (h : StrictOn lt l) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hr : rankIn lt l x = rankIn lt l y) : x = y := by
  by_contra hne
  rcases h.total x hx y hy hne with hxy | hyx
  · exact absurd hr (rankIn_lt_of_lt h hx hy hxy).ne
  · exact absurd hr.symm (rankIn_lt_of_lt h hy hx hyx).ne

/-- **Every number below the length of a list of distinct elements is a rank.** -/
theorem exists_rankIn_eq {l : List α} (h : StrictOn lt l) (hnd : l.Nodup) {k : ℕ} (hk : k < l.length) :
    ∃ x ∈ l, rankIn lt l x = k := by
  classical
  have hsub : l.toFinset.image (rankIn lt l) ⊆ Finset.range l.length := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (rankIn_lt_length h (List.mem_toFinset.mp hx))
  have hcard : (l.toFinset.image (rankIn lt l)).card = (Finset.range l.length).card := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd, Finset.card_range]
    intro x hx y hy hxy
    exact rankIn_injOn h (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hkm : k ∈ l.toFinset.image (rankIn lt l) := by rw [heq]; exact Finset.mem_range.mpr hk
  obtain ⟨x, hx, hxk⟩ := Finset.mem_image.mp hkm
  exact ⟨x, List.mem_toFinset.mp hx, hxk⟩

/-- The element of a given rank, when the rank is below the length. -/
theorem find?_rankIn {l : List α} (h : StrictOn lt l) (hnd : l.Nodup) {k : ℕ} (hk : k < l.length) :
    ∃ x ∈ l, rankIn lt l x = k ∧ (l.find? fun y => rankIn lt l y = k) = some x := by
  obtain ⟨x, hx, hxk⟩ := exists_rankIn_eq h hnd hk
  refine ⟨x, hx, hxk, ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, (l.find? fun y => rankIn lt l y = k) = some y :=
    Option.ne_none_iff_exists'.mp (by
      rw [Ne, List.find?_eq_none]
      intro hall
      exact hall x hx (by simpa using hxk))
  have hymem := List.mem_of_find?_eq_some hy
  have hyk : rankIn lt l y = k := by simpa using List.find?_some hy
  rw [hy, rankIn_injOn h hymem hx (hyk.trans hxk.symm)]

/-- **The list sorted by ranks lists the elements of every rank in turn**, each once. -/
theorem rankSort_eq_map {l : List α} (h : StrictOn lt l) (hnd : l.Nodup) (d : α) :
    rankSort lt l = (List.range l.length).map fun k => (l.find? fun y => rankIn lt l y = k).getD d := by
  unfold rankSort
  rw [List.filterMap_eq_map_iff_forall_eq_some]
  intro k hk
  obtain ⟨x, -, -, hfind⟩ := find?_rankIn h hnd (List.mem_range.mp hk)
  rw [hfind]
  rfl

/-- The member found at rank `k` is a member of rank `k`. -/
theorem getD_find?_rankIn {l : List α} (h : StrictOn lt l) (hnd : l.Nodup) (d : α) {k : ℕ} (hk : k < l.length) :
    (l.find? fun y => rankIn lt l y = k).getD d ∈ l ∧
      rankIn lt l ((l.find? fun y => rankIn lt l y = k).getD d) = k := by
  obtain ⟨x, hx, hxk, hfind⟩ := find?_rankIn h hnd hk
  rw [hfind, Option.getD_some]
  exact ⟨hx, hxk⟩

/-- **The list sorted by ranks is a permutation of the list.** -/
theorem rankSort_perm {l : List α} (h : StrictOn lt l) (hnd : l.Nodup) : (rankSort lt l).Perm l := by
  cases l with
  | nil => simp [rankSort]
  | cons d l' =>
    rw [rankSort_eq_map h hnd d]
    have hmem : ∀ k ∈ List.range (d :: l').length,
        (((d :: l').find? fun y => rankIn lt (d :: l') y = k).getD d) ∈ d :: l' := fun k hk =>
      (getD_find?_rankIn h hnd d (List.mem_range.mp hk)).1
    have hnd' : ((List.range (d :: l').length).map fun k =>
        ((d :: l').find? fun y => rankIn lt (d :: l') y = k).getD d).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      have h1 := (getD_find?_rankIn h hnd d (List.mem_range.mp hi)).2
      have h2 := (getD_find?_rankIn h hnd d (List.mem_range.mp hj)).2
      rw [← h1, ← h2, hij]
    refine (List.subperm_of_subset hnd' fun x hx => ?_).perm_of_length_le (by simp)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hmem k hk

/-- **The list sorted by ranks is increasing.** -/
theorem rankSort_pairwise {l : List α} (h : StrictOn lt l) (hnd : l.Nodup) :
    (rankSort lt l).Pairwise fun a b => lt a b = true := by
  cases l with
  | nil => simp [rankSort]
  | cons d l' =>
    rw [rankSort_eq_map h hnd d, List.pairwise_map]
    refine (List.pairwise_lt_range (n := (d :: l').length)).imp_of_mem ?_
    intro i j hi hj hij
    obtain ⟨hxi, hri⟩ := getD_find?_rankIn h hnd d (List.mem_range.mp hi)
    obtain ⟨hxj, hrj⟩ := getD_find?_rankIn h hnd d (List.mem_range.mp hj)
    have hne : ((d :: l').find? fun y => rankIn lt (d :: l') y = i).getD d ≠
        ((d :: l').find? fun y => rankIn lt (d :: l') y = j).getD d := by
      intro he
      rw [he] at hri
      omega
    rcases h.total _ hxi _ hxj hne with hlt | hgt
    · exact hlt
    · have := rankIn_lt_of_lt h hxj hxi hgt
      omega

/-- **The increasing list of distinct elements with the elements of a list is the list sorted by ranks.** -/
theorem rankSort_eq_of_pairwise {l T : List α} (h : StrictOn lt l) (hnd : l.Nodup) (hT : T.Perm l)
    (hpw : T.Pairwise fun a b => lt a b = true) : rankSort lt l = T := by
  refine List.Perm.eq_of_pairwise (le := fun a b => lt a b = true) ?_ (rankSort_pairwise h hnd) hpw
    ((rankSort_perm h hnd).trans hT.symm)
  intro a b ha hb hab hba
  have ha' : a ∈ l := (rankSort_perm h hnd).subset ha
  have hb' : b ∈ l := hT.subset hb
  rw [h.asymm ha' hb' hab] at hba
  exact absurd hba (by simp)

end SymPlGH.Record.Direct
