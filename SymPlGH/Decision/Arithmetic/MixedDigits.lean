module

public import SymPlGH.Decision.Arithmetic.MixedUnit

/-!
# The digit exponents of the mixed test

Theorem 41.3 (the exponents `[1,1,1,1,u,u+4]` when `3 ∣ N` and `[1,1,1,3]` otherwise, with `u` and `u + 4`
coprime to `N`): every digit exponent is positive and coprime to the period (`mixedExp_pos`, `mixedExp_coprime`), the
first digit has exponent one (`mixedExp_zero`), and at an even period the exponents are coprime to twice the period
(`mixedExp_coprime_two_mul`), so that the twists `σ_{λ_i}` act on the `2N`-th roots of unity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Arithmetic

variable {N : ℕ}

/-- A property of the entries of a list and of the default holds at every lookup. -/
theorem getD_of_forall {P : ℕ → Prop} {l : List ℕ} (hl : ∀ x ∈ l, P x) {dflt : ℕ} (hd : P dflt) (i : ℕ) :
    P (l.getD i dflt) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some x => exact hl x (List.mem_of_getElem? h)

/-- **The entries of the mixed list are positive and coprime to the period.** -/
theorem mixedList_pos_coprime (hN : 1 < N) : ∀ x ∈ mixedList N, 0 < x ∧ x.Coprime N := by
  intro x hx
  unfold mixedList at hx
  split_ifs at hx with h3
  · obtain ⟨hu0, -, hu, hv⟩ := mixedUnit_spec hN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · exact ⟨hu0, hu⟩
    · exact ⟨by omega, hv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · exact ⟨one_pos, Nat.coprime_one_left N⟩
    · refine ⟨by norm_num, (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun h => h3 ?_⟩
      exact Nat.mod_eq_zero_of_dvd h

/-- **Every digit exponent is coprime to the period.** -/
theorem mixedExp_coprime (hN : 1 < N) (i : Fin (mixedPrefix N + 1)) : (mixedExp N i).Coprime N :=
  getD_of_forall (fun x hx => (mixedList_pos_coprime hN x hx).2) (Nat.coprime_one_left N) i

/-- **At an even period the digit exponents are coprime to twice the period.** -/
theorem mixedExp_coprime_two_mul (hN : 1 < N) (he : Even N) (i : Fin (mixedPrefix N + 1)) :
    (mixedExp N i).Coprime (2 * N) := by
  have hc := mixedExp_coprime hN i
  have h2 : (mixedExp N i).Coprime 2 := hc.coprime_dvd_right (even_iff_two_dvd.mp he)
  exact Nat.Coprime.mul_right h2 hc

end SymPlGH.Decision.Arithmetic
