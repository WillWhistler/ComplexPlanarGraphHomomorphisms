module

public import SymPlGH.Decision.Arithmetic.MixedUnit

/-!
# The fifth exponent of the torsion polynomial is at most the period

Section 41 defines the exponents of the torsion polynomial: `(1,1,1,3)` when `3` does not divide the period `N`,
and `(1,1,1,1,expo_5,expo_5+4)` when it does (`mixedList_of_three_dvd`), where `expo_5 = mixedUnit N` is the least
positive integer such that `expo_5` and `expo_5 + 4` are prime to `N`. For every positive even period,
`expo_5 ≤ N` (`mixedUnit_le_testint`). The existence of such an integer below `N` is the Chinese remainder theorem
(`mixedUnits`): the integer congruent to `1` modulo every prime divisor of `N` other than `5`, and to `-1` modulo
`5` if `5` divides `N`, has the property.
-/

@[expose] public section

namespace SymPlGH.Paper.TorsionExponents

open SymPlGH.Decision.Arithmetic

/-- **The exponents when `3` divides the period** (Section 41): `(1,1,1,1,expo_5,expo_5+4)` with
`expo_5 = mixedUnit N`. -/
theorem mixedList_of_three_dvd {N : ℕ} (h3 : 3 ∣ N) :
    mixedList N = [1, 1, 1, 1, mixedUnit N, mixedUnit N + 4] := by
  rw [mixedList, ite_eq_left (Nat.mod_eq_zero_of_dvd h3)]

/-- **`expo_5 ≤ testint`** (Section 41): for a positive even period `N`, the fifth exponent `expo_5 = mixedUnit N`
is a positive integer at most `N` with `expo_5` and `expo_5 + 4` prime to `N`, and it is the least positive
integer with this property. -/
theorem mixedUnit_le_testint {N : ℕ} (hN : 0 < N) (hev : Even N) :
    0 < mixedUnit N ∧ mixedUnit N ≤ N ∧ (mixedUnit N).Coprime N ∧ (mixedUnit N + 4).Coprime N ∧
      ∀ v, 0 < v → v.Coprime N → (v + 4).Coprime N → mixedUnit N ≤ v := by
  have h1 : 1 < N := by
    obtain ⟨r, rfl⟩ := hev
    omega
  obtain ⟨h0, hlt, hc, hc4⟩ := mixedUnit_spec h1
  refine ⟨h0, hlt.le, hc, hc4, fun v hv0 hv hv4 => ?_⟩
  by_contra hlt'
  exact mixedUnit_least h1 (Nat.lt_of_not_le hlt') ⟨hv0, hv, hv4⟩

end SymPlGH.Paper.TorsionExponents
