module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The order of the cups of the removed crossings by buckets (proof of Lemma 14.23)

The cups of the removed crossings of a closed tree are placed in the order of their far sides, the latest first
(`slStubCups`, a stable sort). A stable sort by a key bounded by `m` is the concatenation of the classes of the
keys `m, m - 1, …, 0`, each in its original order (`mergeSort_desc_eq_buckets`): a sorted list is the concatenation
of its classes (`filter_desc_eq_buckets`), and the stable sort keeps the order within a class
(`filter_mergeSort_eq`). So the cups are a map over a fixed number of filters of the stubs (`slStubCups_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH

section Buckets

variable {α : Type} (key : α → ℕ)

/-- The comparison of a sort by a key, the larger key first. -/
def descLe (a b : α) : Bool := decide (key b ≤ key a)

theorem descLe_trans (a b c : α) (h₁ : descLe key a b) (h₂ : descLe key b c) : descLe key a c := by
  simp only [descLe, decide_eq_true_eq] at *
  omega

theorem descLe_total (a b : α) : (descLe key a b || descLe key b a) = true := by
  simp only [descLe, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- **A stable sort keeps the order within a class of the key.** -/
theorem filter_mergeSort_eq (l : List α) (j : ℕ) :
    (l.mergeSort (descLe key)).filter (fun x => decide (key x = j)) = l.filter fun x => decide (key x = j) := by
  have hpw : (l.filter fun x => decide (key x = j)).Pairwise fun a b => descLe key a b := by
    apply List.Pairwise.imp_of_mem _ (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    intro a b ha hb _
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    simp [descLe, ha.2, hb.2]
  have hsub := List.sublist_mergeSort (descLe_trans key) (descLe_total key) hpw List.filter_sublist
  have hsub' : List.Sublist (l.filter fun x => decide (key x = j))
      ((l.mergeSort (descLe key)).filter (fun x => decide (key x = j))) := by
    have := hsub.filter (fun x => decide (key x = j))
    rwa [List.filter_filter, List.filter_congr (fun x _ => Bool.and_self _)] at this
  have hperm := (List.mergeSort_perm l (descLe key)).filter (fun x => decide (key x = j))
  exact (hsub'.eq_of_length hperm.length_eq.symm).symm

/-- In a list sorted with the larger keys first, the filter by one of two classes, the first above the second, is
the filter by the first followed by the filter by the second. -/
theorem filter_or_of_pairwise (p q : α → Bool) (hpq : ∀ a b, p a → q b → ¬ descLe key b a)
    (hd : ∀ a, p a → q a → False) :
    ∀ l : List α, l.Pairwise (fun a b => descLe key a b) →
      l.filter (fun x => p x || q x) = l.filter p ++ l.filter q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := filter_or_of_pairwise p q hpq hd l h.2
    by_cases hp : p x
    · have hq : q x = false := by
        cases hqx : q x
        · rfl
        · exact (hd x hp hqx).elim
      rw [List.filter_cons_of_pos (by simp [hp]), List.filter_cons_of_pos hp, List.filter_cons_of_neg (by simp [hq]),
        ih]
      rfl
    · by_cases hq : q x
      · have hnp : l.filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hpy
          exact hpq y x hpy hq (h.1 y hy)
        simp [List.filter_cons, hp, hq, ih, hnp]
      · simp [List.filter_cons, hp, hq, ih]

/-- The classes of the keys below `n`, the larger first. -/
def descBuckets (l : List α) : ℕ → List α
  | 0 => []
  | n + 1 => l.filter (fun x => decide (key x = n)) ++ descBuckets l n

theorem descBuckets_eq_flatMap (l : List α) : ∀ n,
    descBuckets key l n = ((List.range n).reverse).flatMap fun j => l.filter fun x => decide (key x = j)
  | 0 => rfl
  | n + 1 => by
    rw [descBuckets, descBuckets_eq_flatMap l n, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.flatMap_cons]

/-- **A sorted list is the concatenation of its classes**, the larger keys first. -/
theorem filter_desc_eq_buckets (l : List α) (hl : l.Pairwise fun a b => descLe key a b) :
    ∀ n, descBuckets key l n = l.filter fun x => decide (key x < n)
  | 0 => by simp [descBuckets]
  | n + 1 => by
    rw [descBuckets, filter_desc_eq_buckets l hl n]
    have h := filter_or_of_pairwise key (fun x => decide (key x = n)) (fun x => decide (key x < n))
      (fun a b ha hb => by simp only [descLe, decide_eq_true_eq] at *; omega)
      (fun a ha hb => by simp only [decide_eq_true_eq] at *; omega) l hl
    rw [← h]
    apply List.filter_congr
    intro x _
    cases h1 : decide (key x = n) <;> cases h2 : decide (key x < n) <;> cases h3 : decide (key x < n + 1) <;>
      simp_all <;> omega

/-- **A stable sort by a key bounded by `m`, the larger keys first**, is the concatenation of the classes of the
keys `m, …, 0` of the list, each in its original order. -/
theorem mergeSort_desc_eq_buckets (m : ℕ) (l : List α) (hk : ∀ x ∈ l, key x ≤ m) :
    l.mergeSort (descLe key) = ((List.range (m + 1)).reverse).flatMap fun j => l.filter fun x => decide (key x = j) := by
  have hs := List.pairwise_mergeSort (descLe_trans key) (descLe_total key) l
  have e₁ := filter_desc_eq_buckets key _ hs (m + 1)
  rw [List.filter_eq_self.2 (fun x hx => by
    have := hk x (List.mem_mergeSort.1 hx)
    simp only [decide_eq_true_eq]
    omega)] at e₁
  rw [← e₁, descBuckets_eq_flatMap]
  congr 1
  funext j
  exact filter_mergeSort_eq key l j

end Buckets

/-- **The cups of the removed crossings by buckets**: the stubs of the tree in the classes of the positions of their
far sides, the latest first (the last class, past the end of the items, for a stub without a far side). -/
theorem slStubCups_eq (ws : WordProgram) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool)) :
    slStubCups ws t₀ stubs =
      let its := t₀.ritems
      let pos : ℕ → ℕ := fun k => its.findIdx fun it => decide (it.key = k ∧ it.side = some true)
      let mine := stubs.filter fun x => decide (x.1 ∈ t₀.keys)
      ((((List.range (its.length + 1)).reverse).flatMap fun j => mine.filter fun x => decide (pos x.1 = j)).map
        fun x => (pos x.1, slLetters ws (t₀.contour.drop (pos x.1 + 1)), x.2.1, x.2.2)) := by
  simp only [slStubCups]
  congr 1
  exact mergeSort_desc_eq_buckets (fun x : ℕ × ℕ × Bool => t₀.ritems.findIdx fun it =>
    decide (it.key = x.1 ∧ it.side = some true)) _ _ fun x _ => List.findIdx_le_length

end SymPlGH.Paper.Section14Record
