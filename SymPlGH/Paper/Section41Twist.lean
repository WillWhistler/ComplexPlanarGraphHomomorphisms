module

public import SymPlGH.Decision.Arithmetic.MixedUnit

/-!
# The twisted factors of the synchronised power (Section 41.1)

The exponents `mixedExp N` of a positive even integer `N` are `(1, 1, 1, 3)` when `3 ∤ N` and
`(1, 1, 1, 1, u, u + 4)` when `3 ∣ N`; the `i`-th factor of the synchronised power is twisted by
the automorphism `σ_{λᵢ}` of `ℚ(ζ_N)` (`cycTwist`). The facts:

* `card_twisted_mixedExp`: one factor is twisted, or two when `30` divides `N`: the number of
  exponents other than `1` is `1`, or `2` when `30 ∣ N`.
* `mixedPrefix_add_one`: there are four or six factors.
* `cycTwist_mixedExp_four`, `cycTwist_mixedExp_six`: at `N = 4` and `N = 6` the automorphism of a
  twisted factor is complex conjugation.
* `cycTwist_mixedExp_two`: at `N = 2` every automorphism that occurs is the identity.
* `exists_mixedExp_not_pm_one`: at every other `N` some exponent `v` with `v ≢ ±1` modulo `N`
  occurs.
* `twist_of_factors`: the five facts together.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Twist

open SymPlGH.Decision.Arithmetic IntermediateField

variable {N : ℕ}

theorem one_lt_of_even (hN : 0 < N) (he : Even N) : 1 < N := by
  obtain ⟨k, hk⟩ := he
  omega

theorem mixedExp_mk (k : ℕ) (hk : k < mixedPrefix N + 1) :
    mixedExp N ⟨k, hk⟩ = (mixedList N).getD k 1 := rfl

/-- The number of exponents other than `1`, counted through the list of exponents. -/
theorem card_twisted_eq_sum :
    (Finset.univ.filter fun i : Fin (mixedPrefix N + 1) => mixedExp N i ≠ 1).card =
      ∑ j ∈ Finset.range (mixedPrefix N + 1), if (mixedList N).getD j 1 ≠ 1 then 1 else 0 := by
  rw [Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j => if (mixedList N).getD j 1 ≠ 1 then 1 else 0) _

/-- The number `u` of the exponents is not `1` exactly when `5` divides `N`. -/
theorem mixedUnit_ne_one_iff (h1 : 1 < N) : mixedUnit N ≠ 1 ↔ 5 ∣ N := by
  constructor
  · intro hne
    by_contra h5
    exact hne (mixedUnit_eq_one h1 h5)
  · intro h5 heq
    obtain ⟨-, -, -, hv⟩ := mixedUnit_spec h1
    rw [heq] at hv
    have : Nat.gcd 5 N = 5 := Nat.gcd_eq_left h5
    have hv' : Nat.gcd 5 N = 1 := hv
    omega

/-- **One factor is twisted, or two when `30` divides `N`**: among the exponents of a positive
even `N`, the number of those other than `1` is `2` if `30 ∣ N` and `1` otherwise. -/
theorem card_twisted_mixedExp (hN : 0 < N) (he : Even N) :
    (Finset.univ.filter fun i : Fin (mixedPrefix N + 1) => mixedExp N i ≠ 1).card =
      if 30 ∣ N then 2 else 1 := by
  have h1 := one_lt_of_even hN he
  have h2 : 2 ∣ N := even_iff_two_dvd.mp he
  rw [card_twisted_eq_sum, mixedPrefix_eq]
  by_cases h3 : N % 3 = 0
  · have h30 : 30 ∣ N ↔ 5 ∣ N := by omega
    simp only [h3, ite_true, Finset.sum_range_succ, Finset.sum_range_zero, mixedList]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ne_eq, not_true_eq_false, ite_false]
    have h4 : mixedUnit N + 4 ≠ 1 := by omega
    by_cases h5 : 5 ∣ N
    · have hu := (mixedUnit_ne_one_iff h1).2 h5
      simp [hu, h4, h30.2 h5]
    · have hu : mixedUnit N = 1 := mixedUnit_eq_one h1 h5
      have : ¬ 30 ∣ N := fun h => h5 (h30.1 h)
      simp [hu, this]
  · have h30 : ¬ 30 ∣ N := by omega
    simp [h3, h30, Finset.sum_range_succ, mixedList]

/-- **There are four or six factors.** -/
theorem mixedPrefix_add_one (N : ℕ) : mixedPrefix N + 1 = 4 ∨ mixedPrefix N + 1 = 6 := by
  rw [mixedPrefix_eq]
  split_ifs <;> simp

theorem mixedList_four : mixedList 4 = [1, 1, 1, 3] := by
  rw [mixedList, ite_eq_right (by decide)]

theorem mixedUnit_six : mixedUnit 6 = 1 := by decide

theorem mixedList_six : mixedList 6 = [1, 1, 1, 1, 1, 5] := by
  rw [mixedList, ite_eq_left (by decide), mixedUnit_six]

theorem mixedList_two : mixedList 2 = [1, 1, 1, 3] := by
  rw [mixedList, ite_eq_right (by decide)]

theorem mem_of_mixedExp {i : Fin (mixedPrefix N + 1)} : mixedExp N i ∈ mixedList N := by
  have hi : i.val < (mixedList N).length := by rw [mixedList_length]; exact i.isLt
  rw [mixedExp, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- **At `N = 4` the automorphism of a twisted factor is complex conjugation**: every exponent
other than `1` is `3`, and `σ₃` is complex conjugation on `ℚ(ζ₄)`. -/
theorem cycTwist_mixedExp_four (i : Fin (mixedPrefix 4 + 1)) (hi : mixedExp 4 i ≠ 1) :
    cycTwist 4 (mixedExp 4 i) = cycConj 4 ∧
      ∀ z : cycField 4, ((cycTwist 4 (mixedExp 4 i) z : cycField 4) : ℂ) = star (z : ℂ) := by
  have hm := mem_of_mixedExp (i := i)
  rw [mixedList_four] at hm
  have h3 : mixedExp 4 i = 3 := by simp at hm; omega
  have hc : cycTwist 4 (mixedExp 4 i) = cycConj 4 := by rw [h3]; rfl
  exact ⟨hc, fun z => by rw [hc]; exact coe_cycConj (by norm_num) z⟩

/-- **At `N = 6` the automorphism of a twisted factor is complex conjugation**: every exponent
other than `1` is `5`, and `σ₅` is complex conjugation on `ℚ(ζ₆)`. -/
theorem cycTwist_mixedExp_six (i : Fin (mixedPrefix 6 + 1)) (hi : mixedExp 6 i ≠ 1) :
    cycTwist 6 (mixedExp 6 i) = cycConj 6 ∧
      ∀ z : cycField 6, ((cycTwist 6 (mixedExp 6 i) z : cycField 6) : ℂ) = star (z : ℂ) := by
  have hm := mem_of_mixedExp (i := i)
  rw [mixedList_six] at hm
  have h5 : mixedExp 6 i = 5 := by simp at hm; omega
  have hc : cycTwist 6 (mixedExp 6 i) = cycConj 6 := by rw [h5]; rfl
  exact ⟨hc, fun z => by rw [hc]; exact coe_cycConj (by norm_num) z⟩

/-- **At `N = 2` every automorphism that occurs is the identity.** -/
theorem cycTwist_mixedExp_two (i : Fin (mixedPrefix 2 + 1)) :
    cycTwist 2 (mixedExp 2 i) = AlgHom.id ℚ (cycField 2) := by
  have hm := mem_of_mixedExp (i := i)
  rw [mixedList_two] at hm
  have h : mixedExp 2 i = 1 ∨ mixedExp 2 i = 3 := by simp at hm; omega
  rcases h with h | h
  · rw [h, cycTwist_one]
  · rw [h]
    refine cycField_algHom_ext (by norm_num) ?_
    rw [cycTwist_gen (by norm_num) (by norm_num), AlgHom.id_apply]
    have hsq : AdjoinSimple.gen ℚ (zetaC 2) ^ 2 = 1 := by
      apply Subtype.ext
      simpa using (zetaC_primitive (by norm_num : 0 < 2)).pow_eq_one
    rw [pow_succ, hsq, one_mul]

/-- **At every other `N` some exponent `v ≢ ±1` modulo `N` occurs**: for a positive even `N`
other than `2`, `4` and `6`, some exponent `v` satisfies `v ≢ 1` and `v + 1 ≢ 0` modulo `N`. -/
theorem exists_mixedExp_not_pm_one (hN : 0 < N) (he : Even N) (h2 : N ≠ 2) (h4 : N ≠ 4)
    (h6 : N ≠ 6) : ∃ i : Fin (mixedPrefix N + 1),
      ¬ mixedExp N i ≡ 1 [MOD N] ∧ ¬ mixedExp N i + 1 ≡ 0 [MOD N] := by
  have h1 := one_lt_of_even hN he
  obtain ⟨k, hk⟩ := he
  by_cases h3 : N % 3 = 0
  · have hp : mixedPrefix N = 5 := by rw [mixedPrefix_eq, ite_eq_left h3]
    have hN12 : 12 ≤ N := by omega
    by_cases h5 : 5 ∣ N
    · have hu1 := (mixedUnit_ne_one_iff h1).2 h5
      obtain ⟨hu0, huN, -, hv⟩ := mixedUnit_spec h1
      refine ⟨⟨4, by omega⟩, ?_, ?_⟩
      · rw [mixedExp_mk, mixedList, ite_eq_left h3]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt huN, Nat.mod_eq_of_lt h1]
        exact hu1
      · rw [mixedExp_mk, mixedList, ite_eq_left h3]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        unfold Nat.ModEq
        intro hm
        rw [Nat.zero_mod] at hm
        have hlt : mixedUnit N + 1 ≤ N := huN
        have heq : mixedUnit N + 1 = N := by
          rcases Nat.lt_or_ge (mixedUnit N + 1) N with h | h
          · rw [Nat.mod_eq_of_lt h] at hm; omega
          · omega
        have h3d : 3 ∣ N := Nat.dvd_of_mod_eq_zero h3
        have hg : 3 ∣ Nat.gcd (mixedUnit N + 4) N :=
          Nat.dvd_gcd (by rw [show mixedUnit N + 4 = N + 3 by omega]; exact dvd_add h3d dvd_rfl) h3d
        rw [hv] at hg
        omega
    · have hu : mixedUnit N = 1 := mixedUnit_eq_one h1 h5
      refine ⟨⟨5, by omega⟩, ?_, ?_⟩
      · rw [mixedExp_mk, mixedList, ite_eq_left h3, hu]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (by omega : 1 + 4 < N), Nat.mod_eq_of_lt h1]
        omega
      · rw [mixedExp_mk, mixedList, ite_eq_left h3, hu]
        simp only [List.getD_cons_succ, List.getD_cons_zero]
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (by omega : 1 + 4 + 1 < N), Nat.zero_mod]
        omega
  · have hp : mixedPrefix N = 3 := by rw [mixedPrefix_eq, ite_eq_right h3]
    have hN8 : 8 ≤ N := by omega
    refine ⟨⟨3, by omega⟩, ?_, ?_⟩
    · rw [mixedExp_mk, mixedList, ite_eq_right h3]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (by omega : 3 < N), Nat.mod_eq_of_lt h1]
      omega
    · rw [mixedExp_mk, mixedList, ite_eq_right h3]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (by omega : 3 + 1 < N), Nat.zero_mod]
      omega

/-- **The twisted factors of the synchronised power** (Section 41.1). For a positive even `N`,
the synchronised power has four or six factors, and one of them is twisted, or two when `30`
divides `N`, by automorphisms `σ_v` of `ℚ(ζ_N)`; with these the exponents detect torsion. At
`N = 4` and `N = 6` the automorphism that occurs is complex conjugation, at `N = 2` it is the
identity, and at every other `N` some `σ_v` with `v ≢ ±1` modulo `N` occurs. -/
theorem twist_of_factors (hN : 0 < N) (he : Even N) :
    (mixedPrefix N + 1 = 4 ∨ mixedPrefix N + 1 = 6) ∧
    (Finset.univ.filter fun i : Fin (mixedPrefix N + 1) => mixedExp N i ≠ 1).card =
      (if 30 ∣ N then 2 else 1) ∧
    DetectsTorsion N (mixedExp N) ∧
    (N = 4 → ∀ i : Fin (mixedPrefix N + 1), mixedExp N i ≠ 1 →
      ∀ z : cycField N, ((cycTwist N (mixedExp N i) z : cycField N) : ℂ) = star (z : ℂ)) ∧
    (N = 6 → ∀ i : Fin (mixedPrefix N + 1), mixedExp N i ≠ 1 →
      ∀ z : cycField N, ((cycTwist N (mixedExp N i) z : cycField N) : ℂ) = star (z : ℂ)) ∧
    (N = 2 → ∀ i : Fin (mixedPrefix N + 1), cycTwist N (mixedExp N i) = AlgHom.id ℚ (cycField N)) ∧
    (N ≠ 2 → N ≠ 4 → N ≠ 6 → ∃ i : Fin (mixedPrefix N + 1),
      ¬ mixedExp N i ≡ 1 [MOD N] ∧ ¬ mixedExp N i + 1 ≡ 0 [MOD N]) := by
  refine ⟨mixedPrefix_add_one N, card_twisted_mixedExp hN he, detectsTorsion_mixedExp hN he,
    ?_, ?_, ?_, exists_mixedExp_not_pm_one hN he⟩
  · rintro rfl i hi; exact (cycTwist_mixedExp_four i hi).2
  · rintro rfl i hi; exact (cycTwist_mixedExp_six i hi).2
  · rintro rfl i; exact cycTwist_mixedExp_two i

end SymPlGH.Paper.Twist
