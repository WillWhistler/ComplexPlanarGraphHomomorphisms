module

public import SymPlGH.Decision.Even.Open.Cycles

/-!
# The cycles of a permutation as lists

The orbit of a point under a permutation of a finite type, listed from the point up to its period (`orbitList`), is a
listed cycle (`isCycleList_orbitList`); its entries are the points of the cycle (`mem_orbitList`) and its length is
their number (`length_orbitList`). Listing every cycle once from its least point (`cycleMins`) covers every point once
(`cycleLists_nodup`, `mem_cycleLists`). Listed cycles are carried along an equivalence of permutations
(`IsCycleList.map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

section Orbit

variable {α : Type} [Fintype α] (p : Equiv.Perm α)

/-- **The orbit of a point**, listed from it up to its period. -/
def orbitList (x : α) : List α := (List.range (Function.minimalPeriod p x)).map fun i => (p ^ i) x

/-- Every point of a finite type has positive period under a permutation. -/
theorem minimalPeriod_pos' (x : α) : 0 < Function.minimalPeriod p x := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos p) ?_
  change (⇑p)^[orderOf p] x = x
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

omit [Fintype α] in
/-- The orbit list of `x` has the minimal period of `x` as length. -/
theorem length_orbitList_eq (x : α) : (orbitList p x).length = Function.minimalPeriod p x := by
  simp [orbitList]

omit [Fintype α] in
/-- The `i`-th entry of the orbit list of `x` is `pⁱ x`. -/
theorem orbitList_getElem (x : α) (i : ℕ) (hi : i < (orbitList p x).length) :
    (orbitList p x)[i] = (p ^ i) x := by
  simp [orbitList]

omit [Fintype α] in
/-- The permutation to the minimal period of `x` fixes `x`. -/
theorem pow_minimalPeriod (x : α) : (p ^ Function.minimalPeriod p x) x = x := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact Function.iterate_minimalPeriod

/-- **The orbit of a point is a listed cycle.** -/
theorem isCycleList_orbitList (x : α) : IsCycleList p (orbitList p x) := by
  have hpos := minimalPeriod_pos' p x
  refine ⟨fun h => by
    have := congrArg List.length h
    simp only [orbitList, List.length_map, List.length_range, List.length_nil] at this
    omega, ?_, fun i hi => ?_⟩
  · unfold orbitList
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    have hi' : i ∈ Set.Iio (Function.minimalPeriod p x) := List.mem_range.mp hi
    have hj' : j ∈ Set.Iio (Function.minimalPeriod p x) := List.mem_range.mp hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi' hj' (by
      simp only [Equiv.Perm.iterate_eq_pow]
      exact h)
  · have hlen := length_orbitList_eq p x
    rw [orbitList_getElem, orbitList_getElem, ← Equiv.Perm.mul_apply, ← pow_succ']
    rcases Nat.lt_or_ge (i + 1) (orbitList p x).length with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have he : i + 1 = Function.minimalPeriod p x := by omega
      rw [he, pow_minimalPeriod, hlen, Nat.mod_self, pow_zero]
      rfl

/-- A point lies in its own orbit list. -/
theorem mem_orbitList_self (x : α) : x ∈ orbitList p x := by
  have hpos := minimalPeriod_pos' p x
  simp only [orbitList, List.mem_map, List.mem_range]
  exact ⟨0, hpos, by simp⟩

/-- **The entries of the orbit of `x` are the points of the cycle of `x`.** -/
theorem mem_orbitList (x y : α) : y ∈ orbitList p x ↔ p.SameCycle x y :=
  (isCycleList_orbitList p x).mem_iff (mem_orbitList_self p x) y

/-- The length of the orbit of a point is the number of points of its cycle. -/
theorem length_orbitList [DecidableEq α] (x : α) :
    (orbitList p x).length = (Finset.univ.filter (p.SameCycle x)).card := by
  rw [← List.toFinset_card_of_nodup (isCycleList_orbitList p x).nodup]
  congr 1
  ext y
  simp [mem_orbitList]

end Orbit

/-- **Listed cycles are carried along an equivalence of permutations.** -/
theorem IsCycleList.map {α β : Type} {p : Equiv.Perm α} {q : Equiv.Perm β} {l : List α} (h : IsCycleList p l)
    (f : α → β) (hf : Function.Injective f) (hpq : ∀ a, f (p a) = q (f a)) : IsCycleList q (l.map f) := by
  refine ⟨by simpa using h.1, h.2.1.map hf, fun i hi => ?_⟩
  have hi' : i < l.length := by simpa using hi
  simp only [List.getElem_map, ← hpq]
  rw [h.2.2 i hi']
  simp

section Mins

variable {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)

/-- **A point is the least point of its cycle**, in the numbering of the finite type. -/
def IsCycleMin (x : α) : Prop := ∀ y, p.SameCycle x y → Fintype.equivFin α x ≤ Fintype.equivFin α y

instance (x : α) : Decidable (IsCycleMin p x) := by
  unfold IsCycleMin
  infer_instance

/-- Every element lies on the cycle of some cycle minimum. -/
theorem exists_cycleMin (y : α) : ∃ x, IsCycleMin p x ∧ p.SameCycle x y := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (p.SameCycle y)) (Fintype.equivFin α)
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmin
  exact ⟨x, fun z hz => hmin z (hx.trans hz), hx.symm⟩

omit [DecidableEq α] in
/-- Two cycle minima in the same cycle are equal. -/
theorem cycleMin_unique {x x' : α} (hx : IsCycleMin p x) (hx' : IsCycleMin p x') (h : p.SameCycle x x') : x = x' :=
  (Fintype.equivFin α).injective (le_antisymm (hx x' h) (hx' x h.symm))

/-- The least points of the cycles. -/
def cycleMins : List α := (Finset.univ.filter (IsCycleMin p)).toList

/-- An element lies in the list of cycle minima exactly when it is a cycle minimum. -/
theorem mem_cycleMins (x : α) : x ∈ cycleMins p ↔ IsCycleMin p x := by
  simp [cycleMins]

/-- The list of cycle minima has no duplicates. -/
theorem cycleMins_nodup : (cycleMins p).Nodup := Finset.nodup_toList _

variable (start : α → α) (hstart : ∀ x, p.SameCycle x (start x))

/-- **Every cycle listed once**, each from a chosen point of it. -/
def cycleLists (xs : List α) : List (List α) := xs.map fun x => orbitList p (start x)

omit [DecidableEq α] in
include hstart in
/-- The cycle lists of distinct cycle minima flatten to a list without duplicates. -/
theorem cycleLists_nodup {xs : List α} (hxs : xs.Nodup) (hmin : ∀ x ∈ xs, IsCycleMin p x) :
    (cycleLists p start xs).flatten.Nodup := by
  unfold cycleLists
  refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
    exact (isCycleList_orbitList p _).nodup
  · refine (List.pairwise_map.mpr (hxs.pairwise_of_forall_ne fun x hx y hy hne => ?_))
    intro z hzx hzy
    rw [mem_orbitList] at hzx hzy
    exact hne (cycleMin_unique p (hmin x hx) (hmin y hy)
      (((hstart x).trans hzx).trans ((hstart y).trans hzy).symm))

end Mins

end SymPlGH.Decision.Even.Open
