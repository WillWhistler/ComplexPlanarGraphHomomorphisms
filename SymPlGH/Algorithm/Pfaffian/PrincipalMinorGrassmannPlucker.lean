module

public import SymPlGH.Algorithm.Pfaffian.SortedIndexBridge

/-!
# Grassmann–Plücker relation for principal Pfaffian minors

`pfaffianSet` enumerates a finite index set in increasing order and uses zero
for odd cardinality. This is the principal-minor convention in
Cai–Gorenstein, *Matchgates Revisited*, Theorem 5. The raw normalized
`pfaffian` formula in `Basic.lean` is not used as an odd-size convention.

The proof converts the ordered-index relation to sorted sets. Common indices
give zero by alternation; each remaining term acquires the sign given by its
rank in the symmetric difference.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section
open scoped symmDiff

/-- Pfaffian of a principal minor in increasing index order, with the
standard zero convention on odd index sets. -/
def pfaffianSet {α K : Type} [LinearOrder α] [Field K]
    (A : α → α → K) (s : Finset α) : K :=
  if Even s.card then pfaffianIndexed A (s.orderEmbOfFin rfl) else 0

/-- The principal Pfaffian minor of an even set is the Pfaffian of the submatrix indexed in
    increasing order. -/
lemma pfaffianSet_eq_orderEmbOfFin
    {α K : Type} [LinearOrder α] [Field K] {n : ℕ}
    (A : α → α → K) (s : Finset α) (hs : s.card = n) (hn : Even n) :
    pfaffianSet A s = pfaffianIndexed A (s.orderEmbOfFin hs) := by
  cases hs
  simp [pfaffianSet, hn]

/-- The symmetric difference of a set with a new singleton adds that element. -/
lemma symmDiff_singleton_eq_insert
    {α : Type} [DecidableEq α]
    (s : Finset α) (x : α) (hx : x ∉ s) :
    s ∆ {x} = insert x s := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [Finset.mem_symmDiff, hx]
  · simp [Finset.mem_symmDiff, hy]

/-- The symmetric difference of a set with a singleton of one of its elements removes that element. -/
lemma symmDiff_singleton_eq_erase
    {α : Type} [DecidableEq α]
    (s : Finset α) (x : α) (hx : x ∈ s) :
    s ∆ {x} = s.erase x := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [Finset.mem_symmDiff, hx]
  · simp [Finset.mem_symmDiff, hy]

/-- For a set `s` of odd size, the indexed Pfaffian on the sorted enumeration of `s` with its
    `i`-th element omitted equals the Pfaffian of `s` with that element toggled out. -/
theorem pfaffianIndexed_omit_sorted_eq_toggle
    {α K : Type} [LinearOrder α] [Field K] {m : ℕ}
    (A : α → α → K)
    (s : Finset α) (hs : s.card = 2 * m + 1)
    (i : Fin (2 * m + 1)) :
    pfaffianIndexed A (omitIndex (s.orderEmbOfFin hs) i) =
      pfaffianSet A (s ∆ {s.orderEmbOfFin hs i}) := by
  rw [symmDiff_singleton_eq_erase s _ (s.orderEmbOfFin_mem hs i)]
  let hcard : (s.erase (s.orderEmbOfFin hs i)).card = 2 * m := by
    simp [Finset.card_erase_of_mem (s.orderEmbOfFin_mem hs i), hs]
  rw [pfaffianSet_eq_orderEmbOfFin A _ hcard ⟨m, by omega⟩]
  exact pfaffianIndexed_sorted_erase_at A s hs i

/-- For a set `s` of odd size and `x ∉ s`, the indexed Pfaffian on `x` prepended to the sorted
    enumeration of `s` equals `(-1) ^ #{y ∈ s, y < x}` times the Pfaffian of `s ∪ {x}`. -/
theorem pfaffianIndexed_prepend_sorted_eq_toggle
    {α K : Type} [LinearOrder α] [Field K] {m : ℕ}
    (A : α → α → K)
    (s : Finset α) (hs : s.card = 2 * m + 1)
    (x : α) (hx : x ∉ s) :
    pfaffianIndexed A (prependIndex x (s.orderEmbOfFin hs)) =
      (-1 : K) ^ (s.filter (· < x)).card *
        pfaffianSet A (s ∆ {x}) := by
  let hcard : (insert x s).card = 2 * m + 1 + 1 := by
    simpa [hs] using Finset.card_insert_of_notMem hx
  let p : Fin (2 * m + 1 + 1) :=
    ((insert x s).orderIsoOfFin hcard).symm ⟨x, Finset.mem_insert_self x s⟩
  have hp : (insert x s).orderEmbOfFin hcard p = x := by
    change (((insert x s).orderIsoOfFin hcard) p).val = x
    simp [p]
  have hrank : p.val = (s.filter (· < x)).card := by
    have h := card_filter_lt_orderEmbOfFin (insert x s) hcard p
    rw [hp] at h
    simpa [Finset.filter_insert, lt_irrefl] using h.symm
  rw [symmDiff_singleton_eq_insert s x hx]
  rw [pfaffianSet_eq_orderEmbOfFin A _ hcard ⟨m + 1, by omega⟩]
  rw [← hrank]
  exact pfaffianIndexed_sorted_insert_at A s hs x hx p hp

/-- The indexed Pfaffian vanishes when the prepended index already occurs in the sorted index set. -/
theorem pfaffianIndexed_prepend_sorted_zero_of_mem
    {α K : Type} [LinearOrder α] [Field K] [CharZero K] {m : ℕ}
    (A : α → α → K) (hA : ∀ x y, A y x = -A x y)
    (s : Finset α) (hs : s.card = 2 * m + 1)
    (x : α) (hx : x ∈ s) :
    pfaffianIndexed A (prependIndex x (s.orderEmbOfFin hs)) = 0 := by
  let j : Fin (2 * m + 1) := (s.orderIsoOfFin hs).symm ⟨x, hx⟩
  apply pfaffianIndexed_prepend_zero_of_tail_eq A hA x
    (s.orderEmbOfFin hs) j
  change x = ((s.orderIsoOfFin hs) j).val
  simp [j]

/-- Each term of the `J`-side Pfaffian Plücker expansion equals a term indexed by the symmetric
    difference. -/
theorem pfaffianIndexed_J_term_eq_symmDiff_term
    {α K : Type} [LinearOrder α] [Field K] {p q : ℕ}
    (A : α → α → K)
    (I J : Finset α)
    (hI : I.card = 2 * p + 1) (hJ : J.card = 2 * q + 1)
    (j : Fin (2 * q + 1))
    (hx : J.orderEmbOfFin hJ j ∉ I) :
    (-1 : K) ^ j.val *
      pfaffianIndexed A
        (prependIndex (J.orderEmbOfFin hJ j) (I.orderEmbOfFin hI)) *
      pfaffianIndexed A (omitIndex (J.orderEmbOfFin hJ) j) =
    (-1 : K) ^ (((I ∆ J).filter (· < J.orderEmbOfFin hJ j)).card) *
      pfaffianSet A (I ∆ {J.orderEmbOfFin hJ j}) *
        pfaffianSet A (J ∆ {J.orderEmbOfFin hJ j}) := by
  let x := J.orderEmbOfFin hJ j
  have hrank : j.val = (J.filter (· < x)).card :=
    (card_filter_lt_orderEmbOfFin J hJ j).symm
  rw [pfaffianIndexed_prepend_sorted_eq_toggle A I hI x hx,
    pfaffianIndexed_omit_sorted_eq_toggle A J hJ j]
  rw [hrank, negOne_pow_card_lt_symmDiff I J x]
  ring

/-- Each term of the `I`-side Pfaffian Plücker expansion equals a term indexed by the symmetric
    difference. -/
theorem pfaffianIndexed_I_term_eq_symmDiff_term
    {α K : Type} [LinearOrder α] [Field K] {p q : ℕ}
    (A : α → α → K)
    (I J : Finset α)
    (hI : I.card = 2 * p + 1) (hJ : J.card = 2 * q + 1)
    (i : Fin (2 * p + 1))
    (hx : I.orderEmbOfFin hI i ∉ J) :
    (-1 : K) ^ i.val *
      pfaffianIndexed A (omitIndex (I.orderEmbOfFin hI) i) *
      pfaffianIndexed A
        (prependIndex (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ)) =
    (-1 : K) ^ (((I ∆ J).filter (· < I.orderEmbOfFin hI i)).card) *
      pfaffianSet A (I ∆ {I.orderEmbOfFin hI i}) *
        pfaffianSet A (J ∆ {I.orderEmbOfFin hI i}) := by
  let x := I.orderEmbOfFin hI i
  have hrank : i.val = (I.filter (· < x)).card :=
    (card_filter_lt_orderEmbOfFin I hI i).symm
  rw [pfaffianIndexed_prepend_sorted_eq_toggle A J hJ x hx,
    pfaffianIndexed_omit_sorted_eq_toggle A I hI i]
  rw [hrank, negOne_pow_card_lt_symmDiff I J x]
  ring

/-- A sum over the order embedding of a finite set is the sum over the set. -/
theorem sum_orderEmbOfFin
    {α K : Type} [LinearOrder α] [AddCommMonoid K] {n : ℕ}
    (s : Finset α) (hs : s.card = n) (f : α → K) :
    (∑ i : Fin n, f (s.orderEmbOfFin hs i)) = ∑ x ∈ s, f x := by
  calc
    _ = ∑ x ∈ Finset.image (s.orderEmbOfFin hs) Finset.univ, f x := by
      rw [Finset.sum_image (s.orderEmbOfFin hs).injective.injOn]
    _ = ∑ x ∈ s, f x := by
      rw [Finset.image_orderEmbOfFin_univ s hs]

/-- The sorted symmetric-difference Grassmann–Plücker identity for two
odd principal-minor index sets. -/
theorem pfaffianSet_grassmannPlucker
    {α K : Type} [LinearOrder α] [Field K] [CharZero K]
    {p q : ℕ}
    (A : α → α → K) (hA : ∀ x y, A y x = -A x y)
    (I J : Finset α)
    (hI : I.card = 2 * p + 1) (hJ : J.card = 2 * q + 1) :
    (∑ x ∈ I ∆ J,
      (-1 : K) ^ ((I ∆ J).filter (· < x)).card *
        pfaffianSet A (I ∆ {x}) * pfaffianSet A (J ∆ {x})) = 0 := by
  let F : α → K := fun x =>
    (-1 : K) ^ ((I ∆ J).filter (· < x)).card *
      pfaffianSet A (I ∆ {x}) * pfaffianSet A (J ∆ {x})
  have hJterms :
      (∑ j : Fin (2 * q + 1),
        (-1 : K) ^ j.val *
          pfaffianIndexed A
            (prependIndex (J.orderEmbOfFin hJ j) (I.orderEmbOfFin hI)) *
          pfaffianIndexed A (omitIndex (J.orderEmbOfFin hJ) j)) =
        ∑ x ∈ J, if x ∈ I then 0 else F x := by
    calc
      _ = ∑ j : Fin (2 * q + 1),
            if J.orderEmbOfFin hJ j ∈ I then 0 else
              F (J.orderEmbOfFin hJ j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hx : J.orderEmbOfFin hJ j ∈ I
        · simp [hx, pfaffianIndexed_prepend_sorted_zero_of_mem A hA I hI _ hx]
        · simp only [ite_eq_right hx]
          exact pfaffianIndexed_J_term_eq_symmDiff_term A I J hI hJ j hx
      _ = ∑ x ∈ J, if x ∈ I then 0 else F x :=
        sum_orderEmbOfFin J hJ (fun x => if x ∈ I then 0 else F x)
  have hIterms :
      (∑ i : Fin (2 * p + 1),
        (-1 : K) ^ i.val *
          pfaffianIndexed A (omitIndex (I.orderEmbOfFin hI) i) *
          pfaffianIndexed A
            (prependIndex (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ))) =
        ∑ x ∈ I, if x ∈ J then 0 else F x := by
    calc
      _ = ∑ i : Fin (2 * p + 1),
            if I.orderEmbOfFin hI i ∈ J then 0 else
              F (I.orderEmbOfFin hI i) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hx : I.orderEmbOfFin hI i ∈ J
        · simp [hx, pfaffianIndexed_prepend_sorted_zero_of_mem A hA J hJ _ hx]
        · simp only [ite_eq_right hx]
          exact pfaffianIndexed_I_term_eq_symmDiff_term A I J hI hJ i hx
      _ = ∑ x ∈ I, if x ∈ J then 0 else F x :=
        sum_orderEmbOfFin I hI (fun x => if x ∈ J then 0 else F x)
  have hrestrict (s t : Finset α) :
      (∑ x ∈ s, if x ∈ t then 0 else F x) =
        ∑ x ∈ s \ t, F x := by
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ t <;> simp [hx]
  have hdis : Disjoint (J \ I) (I \ J) := by
    apply Finset.disjoint_left.mpr
    intro x hxJ hxI
    exact (Finset.mem_sdiff.mp hxI).2 (Finset.mem_sdiff.mp hxJ).1
  change (∑ x ∈ I ∆ J, F x) = 0
  calc
    _ = ∑ x ∈ (J \ I) ∪ (I \ J), F x := by
      rw [Finset.symmDiff_def, Finset.union_comm]
    _ = (∑ x ∈ J \ I, F x) + (∑ x ∈ I \ J, F x) :=
      Finset.sum_union hdis
    _ = (∑ x ∈ J, if x ∈ I then 0 else F x) +
        (∑ x ∈ I, if x ∈ J then 0 else F x) := by
      rw [hrestrict J I, hrestrict I J]
    _ = 0 := by
      rw [← hJterms, ← hIterms]
      exact pfaffianIndexed_grassmannPlucker A hA
        (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)

/-- The principal Pfaffian minor of an odd set is zero. -/
theorem pfaffianSet_zero_of_odd
    {α K : Type} [LinearOrder α] [Field K]
    (A : α → α → K) (s : Finset α) (hs : Odd s.card) :
    pfaffianSet A s = 0 := by
  simp [pfaffianSet, (Nat.not_even_iff_odd.mpr hs)]

/-- The symmetric difference of an even set with a singleton has odd size. -/
theorem odd_card_symmDiff_singleton_of_even
    {α : Type} [DecidableEq α]
    (s : Finset α) (x : α) (hs : Even s.card) :
    Odd (s ∆ {x}).card := by
  obtain ⟨m, hm⟩ := hs
  by_cases hx : x ∈ s
  · rw [symmDiff_singleton_eq_erase s x hx]
    have hcard := Finset.card_erase_of_mem hx
    have hpos : 0 < m := by
      have : 0 < s.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    refine ⟨m - 1, ?_⟩
    omega
  · rw [symmDiff_singleton_eq_insert s x hx]
    have hcard := Finset.card_insert_of_notMem hx
    exact ⟨m, by omega⟩

/-- Grassmann–Plücker identity for arbitrary finite principal-minor index
sets. Odd-index Pfaffians use the zero convention in `pfaffianSet`. -/
theorem pfaffianSet_grassmannPlucker_all
    {α K : Type} [LinearOrder α] [Field K] [CharZero K]
    (A : α → α → K) (hA : ∀ x y, A y x = -A x y)
    (I J : Finset α) :
    (∑ x ∈ I ∆ J,
      (-1 : K) ^ ((I ∆ J).filter (· < x)).card *
        pfaffianSet A (I ∆ {x}) * pfaffianSet A (J ∆ {x})) = 0 := by
  by_cases hI : Odd I.card
  · by_cases hJ : Odd J.card
    · obtain ⟨p, hp⟩ := hI
      obtain ⟨q, hq⟩ := hJ
      exact pfaffianSet_grassmannPlucker A hA I J hp hq
    · have hJEven : Even J.card := Nat.not_odd_iff_even.mp hJ
      apply Finset.sum_eq_zero
      intro x _
      rw [pfaffianSet_zero_of_odd A _
        (odd_card_symmDiff_singleton_of_even J x hJEven)]
      ring
  · have hIEven : Even I.card := Nat.not_odd_iff_even.mp hI
    apply Finset.sum_eq_zero
    intro x _
    rw [pfaffianSet_zero_of_odd A _
      (odd_card_symmDiff_singleton_of_even I x hIEven)]
    ring

end
end SymPlGH.Algorithm.Pfaffian
