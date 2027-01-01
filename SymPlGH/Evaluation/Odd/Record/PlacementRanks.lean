module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts

/-!
# Ranks in classes and the stable placements

Lemma 15.24 (the stable placement of the exponent products and its transposition variants).

For a class map `cls` of positions, a position is determined by its class and its rank in the class
(`classRank_injective`), and the ranks of a class are the numbers below its count (`rankEquiv`). In a
list `l` the `r`-th occurrence of `c` (`nthIndexOf`) carries `c` and has `r` earlier occurrences
(`nthIndexOf_spec`).

For a list `E` with the class counts of `cls`, the stable placement with transposition variants `b`
(`placeEquiv b`) sends the position of rank `r` of a class to the occurrence of rank `r` of the class in
`E` (ranks `0` and `1` exchanged on the classes with `b c` and at least two positions). It is the
stable placement after the permutation `swapPerm b`, which is a transposition on each class with `b c`
and at least two positions and the identity on the others (`sign_swapPerm`). Hence every letter-preserving
bijection onto `E` is a stable placement with variants after a permutation even on every class
(`classEven_coset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace VerificationData

open Equiv

/-! ## Ranks in classes -/

/-- Filtering the list of all elements of `Fin n` by `P` keeps as many elements as satisfy `P`. -/
theorem length_filter_finRange {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ((List.finRange n).filter fun j => decide (P j)).length = (Finset.univ.filter P).card := by
  have h : Finset.univ.filter P = ((List.finRange n).filter fun j => decide (P j)).toFinset := by
    ext j
    simp
  rw [h, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]

section Classes

variable {C : Type} [DecidableEq C] {n : ℕ} (cls : Fin n → C)

/-- The class count of `c` is the number of indices in the class of `c`. -/
theorem classCount_eq_card (c : C) :
    classCount cls c = (Finset.univ.filter fun j => cls j = c).card :=
  length_filter_finRange _

/-- The class rank of `i` is the number of earlier indices in its class. -/
theorem classRank_eq_card (i : Fin n) :
    classRank cls i = (Finset.univ.filter fun j => j < i ∧ cls j = cls i).card :=
  length_filter_finRange _

/-- The class of `c` has `classCount cls c` elements. -/
theorem card_class (c : C) : Fintype.card {i // cls i = c} = classCount cls c := by
  rw [Fintype.card_subtype, classCount_eq_card]

/-- The class rank of an index is below the size of its class. -/
theorem classRank_lt (i : Fin n) : classRank cls i < classCount cls (cls i) := by
  rw [classRank_eq_card, classCount_eq_card]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj => ?_).mpr ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · simp
  · simp

/-- Two indices in the same class with the same class rank are equal. -/
theorem classRank_injective {i j : Fin n} (hc : cls i = cls j) (hr : classRank cls i = classRank cls j) :
    i = j := by
  by_contra hne
  have key : ∀ i j : Fin n, cls i = cls j → i < j → classRank cls i < classRank cls j := by
    intro i j hc hij
    rw [classRank_eq_card, classRank_eq_card]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).mpr ⟨i, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨hk.1.trans hij, hk.2.trans hc⟩
    · simp [hij, hc]
    · simp
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd hr (key i j hc h).ne
  · exact absurd hr (key j i hc.symm h).ne'

/-- **The ranks of a class**: a bijection of the positions of a class onto the numbers below its count. -/
def rankEquiv (c : C) : {i // cls i = c} ≃ Fin (classCount cls c) :=
  Equiv.ofBijective (fun i => ⟨classRank cls i.1, by have h := classRank_lt cls i.1; rwa [i.2] at h⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h =>
      Subtype.ext (classRank_injective cls (i.2.trans j.2.symm) (congrArg Fin.val h)), by simp [card_class]⟩)

/-- The rank equivalence of a class sends an index to its class rank. -/
theorem rankEquiv_apply (c : C) (i : {i // cls i = c}) : (rankEquiv cls c i).val = classRank cls i.1 :=
  rfl

/-- The exchange of the ranks `0` and `1` when `s` holds. -/
def swapR (s : Prop) [Decidable s] (r : ℕ) : ℕ := if s then (if r = 0 then 1 else if r = 1 then 0 else r) else r

/-- The swapped rank exchanges the two lowest ranks of the classes flagged by `b` with at least two
elements. -/
theorem swappedRank_eq (b : C → Bool) (i : Fin n) :
    swappedRank cls b i = swapR (b (cls i) ∧ 2 ≤ classCount cls (cls i)) (classRank cls i) := rfl

/-- The rank swap is an involution. -/
theorem swapR_swapR (s : Prop) [Decidable s] (r : ℕ) : swapR s (swapR s r) = r := by
  by_cases h : s
  · rcases r with _ | _ | r <;> simp [swapR, h]
  · simp [swapR, h]

/-- The rank swap preserves the bound `r < k` when it only acts for `k ≥ 2`. -/
theorem swapR_lt {s : Prop} [Decidable s] {r k : ℕ} (hs : s → 2 ≤ k) (hr : r < k) : swapR s r < k := by
  by_cases h : s
  · have := hs h
    rcases r with _ | _ | r <;> simp [swapR, h] <;> omega
  · simpa [swapR, h] using hr

/-- The swapped rank of an index is below the size of its class. -/
theorem swappedRank_lt (b : C → Bool) (i : Fin n) : swappedRank cls b i < classCount cls (cls i) := by
  rw [swappedRank_eq]
  exact swapR_lt (fun h => h.2) (classRank_lt cls i)

end Classes

/-! ## Occurrences in lists -/

section Lists

variable {C : Type} [DecidableEq C]

/-- The `r`-th occurrence index of `c` in `l` holds `c` and is preceded by exactly `r` occurrences
of `c`. -/
theorem nthIndexOf_spec : ∀ (l : List C) (c : C) (r : ℕ), r < l.count c →
    ∃ h : nthIndexOf l c r < l.length, l[nthIndexOf l c r] = c ∧ (l.take (nthIndexOf l c r)).count c = r
  | [], _, _, hr => by simp at hr
  | x :: xs, c, r, hr => by
    by_cases hx : x = c
    · subst hx
      cases r with
      | zero => exact ⟨by simp [nthIndexOf], by simp [nthIndexOf], by simp [nthIndexOf]⟩
      | succ r =>
        have hr' : r < xs.count x := by simp at hr; omega
        obtain ⟨h, h1, h2⟩ := nthIndexOf_spec xs x r hr'
        have e : nthIndexOf (x :: xs) x (r + 1) = nthIndexOf xs x r + 1 := by simp [nthIndexOf]
        rw [e]
        exact ⟨by simp; omega, by simpa using h1, by simp [h2]⟩
    · have hr' : r < xs.count c := by simpa [List.count_cons, hx] using hr
      obtain ⟨h, h1, h2⟩ := nthIndexOf_spec xs c r hr'
      have e : nthIndexOf (x :: xs) c r = nthIndexOf xs c r + 1 := by simp [nthIndexOf, hx]
      rw [e]
      exact ⟨by simp; omega, by simpa using h1, by simp [hx, h2]⟩

/-- The occurrence index function is injective on valid ranks. -/
theorem nthIndexOf_inj {l : List C} {c : C} {r r' : ℕ} (hr : r < l.count c) (hr' : r' < l.count c)
    (h : nthIndexOf l c r = nthIndexOf l c r') : r = r' := by
  obtain ⟨_, _, h1⟩ := nthIndexOf_spec l c r hr
  obtain ⟨_, _, h2⟩ := nthIndexOf_spec l c r' hr'
  rw [← h1, ← h2, h]

/-- The count of `c` in `l` is the number of positions of `l` holding `c`. -/
theorem count_eq_card (l : List C) (c : C) :
    l.count c = (Finset.univ.filter fun a : Fin l.length => l.get a = c).card := by
  rw [← length_filter_finRange]
  conv_lhs => rw [← List.map_get_finRange l]
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  congr 1

end Lists

/-! ## The stable placements -/

section Placement

variable {C : Type} [DecidableEq C] (U E : List C)

/-- The position in `E` of the stable placement with variants `b` of a position of `U`. -/
def placeFun (b : C → Bool) (i : Fin U.length) : ℕ :=
  nthIndexOf E (U.get i) (swappedRank U.get b i)

variable {U E} (hcount : ∀ c, E.count c = classCount U.get c)
include hcount

/-- The stable placement of `i` is a position of `E` holding the `i`-th letter of `U`, preceded by
exactly its swapped rank of occurrences of that letter. -/
theorem placeFun_spec (b : C → Bool) (i : Fin U.length) :
    ∃ h : placeFun U E b i < E.length, E[placeFun U E b i] = U.get i ∧
      (E.take (placeFun U E b i)).count (U.get i) = swappedRank U.get b i :=
  nthIndexOf_spec E (U.get i) _ (by rw [hcount]; exact swappedRank_lt U.get b i)

/-- The stable placement is injective. -/
theorem placeFun_injective (b : C → Bool) {i j : Fin U.length}
    (h : placeFun U E b i = placeFun U E b j) : i = j := by
  obtain ⟨hi, hi1, hi2⟩ := placeFun_spec hcount b i
  obtain ⟨hj, hj1, hj2⟩ := placeFun_spec hcount b j
  have hc : U.get i = U.get j := by
    rw [← hi1, ← hj1]
    simp only [h]
  have hr : swappedRank U.get b i = swappedRank U.get b j := by
    rw [← hi2, ← hj2, h, hc]
  rw [swappedRank_eq, swappedRank_eq, hc] at hr
  have := congrArg (swapR (b (U.get j) = true ∧ 2 ≤ classCount U.get (U.get j))) hr
  rw [swapR_swapR, swapR_swapR] at this
  exact classRank_injective U.get hc this

/-- **The stable placement with variants `b`** as a bijection of positions. -/
def placeEquiv (hlen : U.length = E.length) (b : C → Bool) : Fin U.length ≃ Fin E.length :=
  Equiv.ofBijective (fun i => ⟨placeFun U E b i, (placeFun_spec hcount b i).1⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => placeFun_injective hcount b (congrArg Fin.val h), by simp [hlen]⟩)

end Placement

end VerificationData

end SymPlGH.Evaluation.Odd.Record
