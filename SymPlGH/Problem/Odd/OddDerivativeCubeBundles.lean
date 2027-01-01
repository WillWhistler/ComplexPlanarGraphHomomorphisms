module

public import SymPlGH.Problem.Odd.OddDerivativeCubeResidue

/-!
# Odd-prime bundle lengths for the derivative cube

Three units of the selected prime power have any given total
residue. Multiplying their positive representatives by the
complementary factor gives legal bundle lengths in the full period.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Axis)
open scoped BigOperators

/-- The degree stamp always admits three unit lifts at an odd prime. -/
theorem exists_primePowerUnitTriple {p a : ℕ} (prime : p.Prime) (odd : p ≠ 2)
    (exp : 0 < a) (degree : ℕ) :
    ∃ unit : Axis → ℕ,
      (∀ i, 0 < unit i ∧ unit i < p ^ a ∧ (unit i).Coprime (p ^ a)) ∧
      (∑ i, unit i) ≡ degree [MOD p ^ a] := by
  have : NeZero (p^a) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let pdiv : p ∣ p ^ a := dvd_pow_self p exp.ne'
  let reduce := ZMod.castHom pdiv (ZMod p)
  let d : ZMod (p^a) := degree
  have unit_iff (x : ZMod (p^a)) : IsUnit x ↔ reduce x ≠ 0 := by
    have source := ZMod.natCast_zmod_val x
    rw [← source, ZMod.isUnit_natCast_iff_not_dvd_pow prime exp, map_natCast]
    exact not_congr (ZMod.natCast_eq_zero_iff x.val p).symm
  have two : (2 : ZMod p) ≠ 0 := by
    intro eq
    have pDivTwo : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast eq)
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp pDivTwo)
  have triple : ∃ x : Axis → ZMod (p^a), (∀ i, IsUnit (x i)) ∧ ∑ i, x i = d := by
    by_cases h : IsUnit (d - 2)
    · refine ⟨![1,1,d-2],fun i => ?_,?_⟩
      · fin_cases i
        · exact isUnit_one
        · exact isUnit_one
        · exact h
      · simp [Fin.sum_univ_three]
        ring
    · have dUnit : IsUnit d := by
        apply (unit_iff d).mpr
        intro zero
        apply h
        apply (unit_iff (d-2)).mpr
        rw [map_sub,zero,zero_sub]
        simpa only [map_ofNat,neg_ne_zero] using two
      refine ⟨![1,-1,d],fun i => ?_,?_⟩
      · fin_cases i
        · exact isUnit_one
        · exact isUnit_one.neg
        · exact dUnit
      · simp [Fin.sum_univ_three]
  obtain ⟨x,units,total⟩ := triple
  refine ⟨fun i => (x i).val,fun i => ?_,?_⟩
  · have canonical := ZMod.natCast_zmod_val (x i)
    have co : ((x i).val).Coprime (p^a) := (ZMod.isUnit_iff_coprime _ _).mp
      (canonical.symm ▸ units i)
    have live : 0 < (x i).val := by
      by_contra! h
      have eq : (x i).val = 0 := Nat.eq_zero_of_le_zero h
      have impossible := (ZMod.isUnit_natCast_iff_not_dvd_pow prime exp).mp
        (canonical.symm ▸ units i)
      rw [eq] at impossible
      exact impossible (dvd_zero p)
    exact ⟨live,ZMod.val_lt _,co⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sum]
    simpa only [ZMod.natCast_zmod_val] using total

end SymPlGH.TwoSorted.DerivativeCube
