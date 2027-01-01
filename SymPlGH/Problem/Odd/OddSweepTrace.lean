module

public import SymPlGH.Problem.Odd.OddSweepDiagonal
public import Mathlib.Data.ZMod.Basic

/-!
# Trace of an odd-period phase sweep

Summing the diagonal readouts removes every nontrivial character
defect. Odd return times make the two-step fixed states the ordinary
fixed states. A fixed-state sum given by a nonzero multiple of an
odd number of signs therefore has nonzero trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

private theorem two_step_fixed_iff_of_odd_returns {S : Type*}
    (step : S → S) (returns : ∀ t, ∃ k : ℕ, (step^[2 * k + 1]) t = t) (t : S) :
    step (step t) = t ↔ step t = t := by
  refine ⟨fun fixed => ?_, fun fixed => congrArg step fixed |>.trans fixed⟩
  have even (k : ℕ) : (step^[2 * k]) t = t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply, ih]
      exact fixed
  obtain ⟨k, h⟩ := returns t
  rw [show 2 * k + 1 = (2 * k).succ from rfl, Function.iterate_succ_apply', even] at h
  exact h

variable {S X I : Type*} [Fintype S] [Nonempty S] [Fintype X]

/-- The supplied orthogonality sum is the Fourier selection rule for
the two-step defect. It retains precisely the fixed-state phases. -/
theorem sum_sweepDiagonal_eq_fixedPhases (step : S → S)
    (returns : ∀ t, ∃ k : ℕ, (step^[2 * k + 1]) t = t)
    (phase : X → S → ℂ) (base : S → ℂ) (defect : S → X → ℂ)
    (factor : ∀ x t, phase x t * phase x (step t) =
      (base t * base (step t)) * defect t x)
    (orthogonal : ∀ t, (∑ x, defect t x) =
      if step (step t) = t then (Fintype.card S : ℂ) else 0) :
    (∑ x, sweepDiagonal step (phase x)) = ∑ t, if step t = t then base t ^ 2 else 0 := by
  classical
  have count : (Fintype.card S : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := S)).ne'
  simp only [sweepDiagonal, factor, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orthogonal]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [two_step_fixed_iff_of_odd_returns step returns]
  by_cases fixed : step t = t
  · simp [fixed, count, pow_two]
  · simp [fixed]

/-- An odd number of integer signs cannot sum to zero. -/
theorem sum_signs_ne_zero_of_odd_card [Fintype I] (sign : I → ℤ)
    (unit : ∀ i, sign i = 1 ∨ sign i = -1) (odd : Odd (Fintype.card I)) :
    (∑ i, sign i) ≠ 0 := by
  have parity (i : I) : (sign i : ZMod 2) = 1 := by
    rcases unit i with h | h
    · rw [h, Int.cast_one]
    · rw [h]
      decide
  intro zero
  have modTwo := congrArg (fun z : ℤ => (z : ZMod 2)) zero
  change (((∑ i, sign i) : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) at modTwo
  rw [Int.cast_sum, Int.cast_zero] at modTwo
  simp only [parity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at modTwo
  obtain ⟨k, hk⟩ := odd
  rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide,
    zero_mul, zero_add, Nat.cast_one] at modTwo
  exact one_ne_zero modTwo

end SymPlGH.TwoSorted
