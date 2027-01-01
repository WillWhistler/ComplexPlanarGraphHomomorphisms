module

public import SymPlGH.Problem.Odd.OddSweepDiagonal

/-!
# Bent midpoint phases and odd sweeps

If all translated sweep phases equal one, the midpoint equations
turn the translated spectrum into a scalar times a character.
Its sum then has modulus zero or the order of the chart, contrary
to bentness on that chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators

variable {A : Type*} [Fintype A] [AddCommGroup A]

/-- Under the midpoint hypothesis, the phase sum does not have squared norm equal to the group
    order. -/
theorem norm_sq_sum_ne_of_midpoint (phase : A → ℂ) (half : A → A)
    (unit : ∀ x, ‖phase x‖ = 1) (large : 1 < Fintype.card A)
    (midpoint : ∀ x y, phase (half (x + y)) ^ 2 = phase x * phase y) :
    ‖∑ x, phase x‖ ^ 2 ≠ (Fintype.card A : ℝ) := by
  have multiply (x y : A) : phase (x + y) * phase 0 = phase x * phase y := by
    have origin := midpoint (x + y) 0
    rw [add_zero] at origin
    exact origin.symm.trans (midpoint x y)
  have count : (1 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast large
  intro bent
  by_cases constant : ∀ x, phase x = phase 0
  · have full : ‖∑ x, phase x‖ = (Fintype.card A : ℝ) := by
      calc
        _ = ‖∑ _ : A, phase 0‖ := congrArg norm (Finset.sum_congr rfl (fun x _ => constant x))
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
            Complex.norm_natCast, unit, mul_one]
    rw [full] at bent
    nlinarith
  · obtain ⟨x, different⟩ := not_forall.mp constant
    have translate : (∑ y, phase (y + x)) = ∑ y, phase y := Equiv.sum_comp (Equiv.addRight x) phase
    have prod : (∑ y, phase y) * phase 0 = (∑ y, phase y) * phase x := by
      calc
        _ = (∑ y, phase (y + x)) * phase 0 := congrArg (· * phase 0) translate.symm
        _ = ∑ y, phase y * phase x := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun y _ => multiply y x)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hzero : (∑ y, phase y) * (phase 0 - phase x) = 0 := by
      rw [mul_sub, prod, sub_self]
    have zero := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr (Ne.symm different))
    rw [zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at bent
    linarith

/-- The squared-transfer readout has an intermediate modulus when
all sweeps have odd returns and the translated chart phases are bent. -/
theorem exists_intermediate_sweepDiagonal_of_bent {S X : Type*} [Fintype S] [Fintype X]
    (step : S → S) (legs : S ≃ A × A) (half : A → A)
    (phase : X → S → ℂ) (spectrum : X → A → ℂ)
    (returns : ∀ t, ∃ k : ℕ, (step^[2 * k + 1]) t = t) (N : ℕ)
    (odd : Odd N) (period : ∀ x t, phase x t ^ N = 1)
    (trivial : ∀ x, ∃ t, phase x t * phase x (step t) = 1)
    (shape : ∀ x t, phase x t * (spectrum x (legs t).1 * spectrum x (legs t).2) =
      spectrum x (half ((legs t).1 + (legs t).2)) ^ 2)
    (unit : ∀ x a, ‖spectrum x a‖ = 1) (large : 1 < Fintype.card A)
    (bent : ∀ x, ‖∑ a, spectrum x a‖ ^ 2 = (Fintype.card A : ℝ))
    (trace : (∑ x, sweepDiagonal step (phase x)) ≠ 0) :
    ∃ x, 0 < ‖sweepDiagonal step (phase x)‖ ∧ ‖sweepDiagonal step (phase x)‖ < 1 := by
  let _ : Nonempty S := ⟨legs.symm (0, 0)⟩
  refine exists_intermediate_sweepDiagonal step phase returns N odd period trivial ?_ trace
  intro x
  by_contra h
  push Not at h
  apply norm_sq_sum_ne_of_midpoint (spectrum x) half (unit x) large ?_ (bent x)
  intro a b
  have value := shape x (legs.symm (a, b))
  rw [h, one_mul, Equiv.apply_symm_apply] at value
  exact value.symm

end SymPlGH.TwoSorted
