module

public import SymPlGH.Algorithm.Pfaffian.IndexedAlternation
public import Mathlib.Data.Finset.SymmDiff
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
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Sorted indices for Pfaffian minors

Deletion and insertion in a sorted finset agree with deletion and insertion
in its indexed vector. The symmetric-difference parity lemma records the
sign needed when one index moves between two principal minors.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped symmDiff

/-- Erasing a member of a sorted finset corresponds to skipping its index. -/
theorem orderEmbOfFin_erase_at
    {α : Type} [LinearOrder α] {n : ℕ}
    (s : Finset α) (hs : s.card = n + 1) (i : Fin (n + 1)) :
    (fun j : Fin n => s.orderEmbOfFin hs (i.succAbove j)) =
      (s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin
        (by simp [Finset.card_erase_of_mem (s.orderEmbOfFin_mem hs i), hs]) := by
  apply Finset.orderEmbOfFin_unique
  · intro j
    simp only [Finset.mem_erase]
    constructor
    · intro heq
      have h := (s.orderEmbOfFin hs).injective heq
      exact (Fin.succAbove_ne i j) h
    · exact s.orderEmbOfFin_mem hs _
  · exact (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove i)

/-- Inserting a new member into a sorted finset agrees with inserting it
at its unique sorted position in the index vector. -/
theorem orderEmbOfFin_insert_at
    {α : Type} [LinearOrder α] {n : ℕ}
    (s : Finset α) (hs : s.card = n) (x : α) (hx : x ∉ s)
    (p : Fin (n + 1))
    (hp : (insert x s).orderEmbOfFin
      (by simpa [hs] using Finset.card_insert_of_notMem hx) p = x) :
    ((insert x s).orderEmbOfFin
      (by simpa [hs] using Finset.card_insert_of_notMem hx) : Fin (n + 1) → α) =
        p.insertNth x (s.orderEmbOfFin hs) := by
  let ht : (insert x s).card = n + 1 := by
    simpa [hs] using Finset.card_insert_of_notMem hx
  let t := (insert x s).orderEmbOfFin ht
  have htail : (fun j : Fin n => t (p.succAbove j)) =
      s.orderEmbOfFin hs := by
    have h := orderEmbOfFin_erase_at (insert x s) ht p
    simpa [t, hp, Finset.erase_insert hx] using h
  change (t : Fin (n + 1) → α) = p.insertNth x (s.orderEmbOfFin hs)
  funext j
  rcases Fin.eq_self_or_eq_succAbove p j with h | ⟨k, hk⟩
  · subst j
    simp [t, hp]
  · subst j
    simpa using congrFun htail k

/-- A sorted principal minor with one member erased is the indexed
Pfaffian formed by omitting that member's position. -/
theorem pfaffianIndexed_sorted_erase_at
    {α K : Type} [LinearOrder α] [Field K] {m : ℕ}
    (A : α → α → K)
    (s : Finset α) (hs : s.card = 2 * m + 1)
    (i : Fin (2 * m + 1)) :
    pfaffianIndexed A (omitIndex (s.orderEmbOfFin hs) i) =
      pfaffianIndexed A
        ((s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin (k := 2 * m)
          (by
            show (s.erase (s.orderEmbOfFin hs i)).card = 2 * m
            simp [Finset.card_erase_of_mem (s.orderEmbOfFin_mem hs i), hs])) := by
  congr 1
  funext j
  exact congrFun (orderEmbOfFin_erase_at s hs i) j

/-- Prepending a new index to an odd sorted set agrees, up to its insertion
sign, with the Pfaffian of the sorted enlarged set. -/
theorem pfaffianIndexed_sorted_insert_at
    {α K : Type} [LinearOrder α] [Field K] {m : ℕ}
    (A : α → α → K)
    (s : Finset α) (hs : s.card = 2 * m + 1)
    (x : α) (hx : x ∉ s)
    (p : Fin (2 * m + 1 + 1))
    (hp : (insert x s).orderEmbOfFin (k := 2 * m + 1 + 1)
      (by simpa [hs] using Finset.card_insert_of_notMem hx) p = x) :
    pfaffianIndexed A (prependIndex x (s.orderEmbOfFin hs)) =
      (-1 : K) ^ p.val * pfaffianIndexed A
        ((insert x s).orderEmbOfFin (k := 2 * m + 1 + 1)
          (by simpa [hs] using Finset.card_insert_of_notMem hx)) := by
  rw [pfaffianIndexed_prepend_eq_insertNth A p x (s.orderEmbOfFin hs)]
  congr 1
  exact (orderEmbOfFin_insert_at s hs x hx p hp).symm ▸ rfl

/-- The index of a member in the sorted enumeration is the number of
members of the finset strictly before it. -/
theorem card_filter_lt_orderEmbOfFin
    {α : Type} [LinearOrder α] {n : ℕ}
    (s : Finset α) (hs : s.card = n) (i : Fin n) :
    (s.filter (· < s.orderEmbOfFin hs i)).card = i.val := by
  have himage :
      (Finset.Iio i).image (s.orderEmbOfFin hs) =
        s.filter (· < s.orderEmbOfFin hs i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨s.orderEmbOfFin_mem hs j,
        (s.orderEmbOfFin hs).strictMono (Finset.mem_Iio.mp hj)⟩
    · intro hx
      have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
      have hxu : x ∈ Finset.image (s.orderEmbOfFin hs) Finset.univ := by
        have hmap : Finset.image (s.orderEmbOfFin hs) Finset.univ = s :=
          Finset.image_orderEmbOfFin_univ s hs
        exact hmap.symm ▸ hxs
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxu
      refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
      exact Finset.mem_Iio.mpr ((s.orderEmbOfFin hs).lt_iff_lt.mp
        (Finset.mem_filter.mp hx).2)
  rw [← himage, Finset.card_image_of_injective _
    (s.orderEmbOfFin hs).injective, Fin.card_Iio]

/-- The parity of a symmetric difference is the sum of the two cardinality
parities. -/
theorem negOne_pow_card_symmDiff
    {α K : Type} [DecidableEq α] [Field K]
    (s t : Finset α) :
    (-1 : K) ^ (s ∆ t).card =
      (-1 : K) ^ s.card * (-1 : K) ^ t.card := by
  have hdis : Disjoint (s \ t) (t \ s) := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxt
    exact (Finset.mem_sdiff.mp hxt).2 (Finset.mem_sdiff.mp hxs).1
  have hdiff : (s ∆ t).card = (s \ t).card + (t \ s).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdis]
  have hs := Finset.card_sdiff_add_card_inter s t
  have ht := Finset.card_sdiff_add_card_inter t s
  have hsum : s.card + t.card = (s ∆ t).card +
      2 * (s ∩ t).card := by
    rw [Finset.inter_comm t s] at ht
    omega
  calc
    (-1 : K) ^ (s ∆ t).card =
        (-1 : K) ^ ((s ∆ t).card + 2 * (s ∩ t).card) := by
      rw [pow_add, pow_mul]
      simp
    _ = (-1 : K) ^ (s.card + t.card) := by rw [hsum]
    _ = (-1 : K) ^ s.card * (-1 : K) ^ t.card := pow_add _ _ _

/-- The sign of a position in the sorted symmetric difference is the
product of the two sorted-list position signs. -/
theorem negOne_pow_card_lt_symmDiff
    {α K : Type} [LinearOrder α] [Field K]
    (s t : Finset α) (x : α) :
    (-1 : K) ^ ((s ∆ t).filter (· < x)).card =
      (-1 : K) ^ (s.filter (· < x)).card *
        (-1 : K) ^ (t.filter (· < x)).card := by
  have hfilter : (s ∆ t).filter (· < x) =
      (s.filter (· < x)) ∆ (t.filter (· < x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilter]
  exact negOne_pow_card_symmDiff (s.filter (· < x)) (t.filter (· < x))

end SymPlGH.Algorithm.Pfaffian
