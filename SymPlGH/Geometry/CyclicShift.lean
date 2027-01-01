module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Fin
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# A cyclic shift of an increasing sequence of residues

If `p₀ < p₁ < … < p_{n-1} < L` and `s < L`, the residues `(p_i + s) mod L`
are ordered as the indices shifted cyclically: the indices whose sum
wraps past `L` come first (`order_shift`). This is the order of a cyclic
subsequence of a cyclic row read from a cut point.
-/

@[expose] public section

namespace SymPlGH.CyclicShift

/-- A downward-closed set of indices is an initial segment. -/
theorem mem_iff_lt_card {n : ℕ} (S : Finset (Fin n)) (down : ∀ i j, i ≤ j → j ∈ S → i ∈ S)
    (i : Fin n) : i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have sub : Finset.Iic i ⊆ S := fun j hj => down j i (Finset.mem_Iic.mp hj) hi
    have := Finset.card_le_card sub
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hni
    have sub : S ⊆ Finset.Iio i := fun j hj => by
      rw [Finset.mem_Iio]
      by_contra hle
      push Not at hle
      exact hni (down i j hle hj)
    have := Finset.card_le_card sub
    rw [Fin.card_Iio] at this
    omega

/-- **The cyclic order of shifted residues.** -/
theorem order_shift {n L : ℕ} (p : Fin n → ℕ) (hp : StrictMono p) (hL : ∀ i, p i < L) (s : ℕ)
    (hs : s < L) : ∃ c : ℕ, ∀ i j : Fin n,
      (p i + s) % L < (p j + s) % L ↔ (i.val + c) % n < (j.val + c) % n := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => p i + s < L
  have down : ∀ i j, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_le_of_lt (by have := hp.monotone hij; omega) hj
  have key (i : Fin n) : p i + s < L ↔ i.val < S.card := by
    rw [← mem_iff_lt_card S down i]; simp [S]
  have hcard : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  refine ⟨n - S.card, fun i j => ?_⟩
  have vi : (p i + s) % L = if p i + s < L then p i + s else p i + s - L := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hL i; omega)]
  have vj : (p j + s) % L = if p j + s < L then p j + s else p j + s - L := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := hL j; omega)]
  have si : (i.val + (n - S.card)) % n =
      if i.val < S.card then i.val + (n - S.card) else i.val - S.card := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have sj : (j.val + (n - S.card)) % n =
      if j.val < S.card then j.val + (n - S.card) else j.val - S.card := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have mono : p i < p j ↔ i.val < j.val := hp.lt_iff_lt
  have ki := key i
  have kj := key j
  rw [vi, vj, si, sj]
  have hpi := hL i
  have hpj := hL j
  split_ifs <;> omega

end SymPlGH.CyclicShift
