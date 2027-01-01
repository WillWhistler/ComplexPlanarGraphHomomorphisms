module

public import SymPlGH.Algorithm.Pfaffian.PrincipalMinorGrassmannPlucker

/-!
# Principal Pfaffian with an isolated chord

When one new chord endpoint has no matrix entries to the old retained
vertices, the sorted principal Pfaffian factors through the chord entry.
The insertion sign is the parity of old retained vertices strictly
between the two chord endpoints.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian
noncomputable section
open scoped Classical

/-- An isolated chord contributes its entry times the complementary
principal Pfaffian, with the sorted insertion sign explicit. -/
theorem pfaffianSet_isolatedChord_raw
    {V K : Type} [LinearOrder V] [Field K] [CharZero K]
    {m : ℕ}
    (A : V → V → K) (hA : ∀ x y, A y x = -A x y)
    (S : Finset V) (hS : S.card = 2 * m)
    (a b : V) (ha : a ∉ S) (hb : b ∉ S) (hab : a < b)
    (hzero : ∀ x ∈ S, A a x = 0) :
    pfaffianSet A (insert a (insert b S)) =
      (-1 : K) ^ ((S.filter (· < a)).card +
        (S.filter (· < b)).card) * A a b * pfaffianSet A S := by
  let T := insert b S
  have hTcard : T.card = 2 * m + 1 := by
    simp [T, Finset.card_insert_of_notMem hb, hS]
  have haT : a ∉ T := by
    simp [T, ha, ne_of_lt hab]
  let j : Fin (2 * m + 1) :=
    (T.orderIsoOfFin hTcard).symm ⟨b, Finset.mem_insert_self b S⟩
  have hj : T.orderEmbOfFin hTcard j = b := by
    change ((T.orderIsoOfFin hTcard)
      ((T.orderIsoOfFin hTcard).symm
        ⟨b, Finset.mem_insert_self b S⟩)).val = b
    simp
  have hjrank : j.val = (S.filter (· < b)).card := by
    have hrank := card_filter_lt_orderEmbOfFin T hTcard j
    rw [hj] at hrank
    simpa [T, Finset.filter_insert, lt_irrefl] using hrank.symm
  have hzeroTerm (k : Fin (2 * m + 1)) (hk : k ≠ j) :
      A a (T.orderEmbOfFin hTcard k) = 0 := by
    have hkT : T.orderEmbOfFin hTcard k ∈ T :=
      T.orderEmbOfFin_mem hTcard k
    have hkNe : T.orderEmbOfFin hTcard k ≠ b := by
      intro heq
      apply hk
      exact (T.orderEmbOfFin hTcard).injective (heq.trans hj.symm)
    have hkS : T.orderEmbOfFin hTcard k ∈ S := by
      rcases Finset.mem_insert.mp hkT with heq | hmem
      · exact False.elim (hkNe heq)
      · exact hmem
    exact hzero _ hkS
  have hpre := pfaffianIndexed_prepend A hA a
    (T.orderEmbOfFin hTcard)
  have hpreValue :
      pfaffianIndexed A (prependIndex a (T.orderEmbOfFin hTcard)) =
        (-1 : K) ^ j.val * A a b * pfaffianSet A S := by
    rw [hpre]
    rw [Finset.sum_eq_single j]
    · rw [hj, pfaffianIndexed_omit_sorted_eq_toggle A T hTcard j]
      rw [hj, symmDiff_singleton_eq_erase T b (Finset.mem_insert_self b S)]
      simp [T, Finset.erase_insert hb]
    · intro k _ hk
      simp [hzeroTerm k hk]
    · intro hjnot
      exact False.elim (hjnot (Finset.mem_univ j))
  have hsorted := pfaffianIndexed_prepend_sorted_eq_toggle
    A T hTcard a haT
  rw [symmDiff_singleton_eq_insert T a haT] at hsorted
  have hTfilter : (T.filter (· < a)).card = (S.filter (· < a)).card := by
    simp [T, Finset.filter_insert, not_lt.mpr (le_of_lt hab)]
  have hsignSq :
      (-1 : K) ^ (T.filter (· < a)).card *
        (-1 : K) ^ (T.filter (· < a)).card = 1 := by
    rw [← pow_add, ← two_mul]
    simp [pow_mul]
  calc
    pfaffianSet A (insert a (insert b S)) =
        ((-1 : K) ^ (T.filter (· < a)).card *
          (-1 : K) ^ (T.filter (· < a)).card) *
            pfaffianSet A (insert a T) := by
      rw [hsignSq, one_mul]
    _ = (-1 : K) ^ (T.filter (· < a)).card *
          pfaffianIndexed A (prependIndex a (T.orderEmbOfFin hTcard)) := by
      rw [hsorted]
      ring
    _ = (-1 : K) ^ ((S.filter (· < a)).card +
          (S.filter (· < b)).card) * A a b * pfaffianSet A S := by
      rw [hpreValue, hTfilter, hjrank, pow_add]
      ring

/-- The two sorted insertion ranks have the parity of the number of
retained vertices strictly between the chord ends. -/
theorem negOne_pow_chordInterval
    {V K : Type} [LinearOrder V] [Ring K]
    (S : Finset V) (a b : V) (ha : a ∉ S) (hab : a < b) :
    (-1 : K) ^ ((S.filter (· < a)).card +
      (S.filter (· < b)).card) =
    (-1 : K) ^ (S.filter (fun x => a < x ∧ x < b)).card := by
  have hdecomp : S.filter (· < b) =
      S.filter (· < a) ∪ S.filter (fun x => a < x ∧ x < b) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxS, hxb⟩
      rcases lt_trichotomy x a with hxa | hxa | hax
      · exact Or.inl ⟨hxS, hxa⟩
      · exact False.elim (ha (hxa ▸ hxS))
      · exact Or.inr ⟨hxS, hax, hxb⟩
    · rintro (⟨hxS, hxa⟩ | ⟨hxS, hax, hxb⟩)
      · exact ⟨hxS, lt_trans hxa hab⟩
      · exact ⟨hxS, hxb⟩
  have hdisjoint : Disjoint (S.filter (· < a))
      (S.filter (fun x => a < x ∧ x < b)) := by
    apply Finset.disjoint_left.mpr
    intro x hx1 hx2
    have hxa := (Finset.mem_filter.mp hx1).2
    have hax := (Finset.mem_filter.mp hx2).2.1
    exact (not_lt_of_ge (le_of_lt hax)) hxa
  have hcard : (S.filter (· < b)).card =
      (S.filter (· < a)).card +
        (S.filter (fun x => a < x ∧ x < b)).card := by
    rw [hdecomp, Finset.card_union_of_disjoint hdisjoint]
  rw [hcard]
  calc
      (-1 : K) ^ ((S.filter (· < a)).card +
          ((S.filter (· < a)).card +
            (S.filter (fun x => a < x ∧ x < b)).card)) =
        (-1 : K) ^ (2 * (S.filter (· < a)).card +
          (S.filter (fun x => a < x ∧ x < b)).card) := by
        congr 1
        omega
      _ = _ := by
        rw [pow_add, pow_mul]
        simp

/-- An isolated chord has the sign of the number of retained vertices
strictly between its endpoints. -/
theorem pfaffianSet_isolatedChord
    {V K : Type} [LinearOrder V] [Field K] [CharZero K]
    {m : ℕ}
    (A : V → V → K) (hA : ∀ x y, A y x = -A x y)
    (S : Finset V) (hS : S.card = 2 * m)
    (a b : V) (ha : a ∉ S) (hb : b ∉ S) (hab : a < b)
    (hzero : ∀ x ∈ S, A a x = 0) :
    pfaffianSet A (insert a (insert b S)) =
      (-1 : K) ^ (S.filter (fun x => a < x ∧ x < b)).card *
        A a b * pfaffianSet A S := by
  rw [pfaffianSet_isolatedChord_raw A hA S hS a b ha hb hab hzero,
    negOne_pow_chordInterval S a b ha hab]

end
end SymPlGH.Algorithm.Pfaffian
