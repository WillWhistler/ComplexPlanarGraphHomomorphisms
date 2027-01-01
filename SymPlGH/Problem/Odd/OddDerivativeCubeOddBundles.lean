module

public import Mathlib.Data.Nat.Factorization.Induction
public import SymPlGH.Problem.Odd.OddDerivativeCubeBundles

/-!
# Signed bundle lengths for a whole odd period
-/

@[expose] public section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Axis)
open scoped BigOperators

private theorem exists_oddUnitTriple_aux (period : ℕ) (odd : Odd period) (degree : ℕ) :
    ∃ unit : Axis → ℕ, (∀ i, unit i < period ∧ (unit i).Coprime period) ∧
      (∑ i, unit i) ≡ degree [MOD period] := by
  induction period using Nat.recOnPosPrimePosCoprime with
  | zero => simp at odd
  | one =>
    exact ⟨fun _ => 0,fun _ => ⟨Nat.zero_lt_one,Nat.coprime_one_right _⟩,Nat.modEq_one⟩
  | prime_pow p n prime positive =>
    have oddPrime := odd.ne_two_of_dvd_nat (dvd_pow_self p positive.ne')
    obtain ⟨unit,range,total⟩ := exists_primePowerUnitTriple prime oddPrime positive degree
    exact ⟨unit,fun i => (range i).2,total⟩
  | coprime a b wideA wideB coprime ha hb =>
    obtain ⟨u,urange,usum⟩ := ha (odd.of_dvd_nat (dvd_mul_right a b))
    obtain ⟨v,vrange,vsum⟩ := hb (odd.of_dvd_nat (dvd_mul_left b a))
    let w (i : Axis) := Nat.chineseRemainder coprime (u i) (v i)
    refine ⟨fun i => (w i).val,fun i => ?_,?_⟩
    · have atA : ((w i).val).Coprime a := (w i).property.1.gcd_eq.trans (urange i).2
      have atB : ((w i).val).Coprime b := (w i).property.2.gcd_eq.trans (vrange i).2
      exact ⟨Nat.chineseRemainder_lt_mul coprime _ _ (by omega) (by omega),atA.mul_right atB⟩
    · apply (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp
      simp only [Fin.sum_univ_three]
      constructor
      · refine (Nat.ModEq.add (Nat.ModEq.add (w 0).property.1 (w 1).property.1) (w 2).property.1).trans ?_
        simpa only [Fin.sum_univ_three] using usum
      · refine (Nat.ModEq.add (Nat.ModEq.add (w 0).property.2 (w 1).property.2) (w 2).property.2).trans ?_
        simpa only [Fin.sum_univ_three] using vsum

/-- At an odd period greater than one, any degree is the sum of
three positive unit residues. -/
theorem exists_oddUnitTriple (period : ℕ) (odd : Odd period) (wide : 1 < period) (degree : ℕ) :
    ∃ unit : Axis → ℕ, (∀ i, 0 < unit i ∧ unit i < period ∧ (unit i).Coprime period) ∧
      (∑ i, unit i) ≡ degree [MOD period] := by
  obtain ⟨unit,range,total⟩ := exists_oddUnitTriple_aux period odd degree
  refine ⟨unit,fun i => ⟨?_,range i⟩,total⟩
  have coprime := (range i).2
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero,Nat.coprime_zero_left] at coprime
  omega

end SymPlGH.TwoSorted.DerivativeCube
