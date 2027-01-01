module

public import SymPlGH.Problem.Flat.FlatPowerSums
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Topology.WithTopology

/-!
# Diagonals of an odd-period phase sweep

An average of the two-step phases has modulus at most one. A trivial
state fixes its phase at saturation. Odd return times and an odd root
period then force the one-step phases to be trivial at that position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators

variable {S X : Type*} [Fintype S] [Nonempty S]

/-- The normalized two-step readout of the phases at a position. -/
def sweepDiagonal (step : S → S) (phase : S → ℂ) : ℂ :=
  (∑ t, phase t * phase (step t)) / (Fintype.card S : ℂ)

omit [Nonempty S] in
private theorem norm_sweepDiagonal (step : S → S) (phase : S → ℂ) :
    ‖sweepDiagonal step phase‖ = ‖∑ t, phase t * phase (step t)‖ / (Fintype.card S : ℝ) := by
  rw [sweepDiagonal, norm_div, Complex.norm_natCast]

private theorem sweepDiagonal_norm_le_one (step : S → S) (phase : S → ℂ)
    (unit : ∀ t, ‖phase t‖ = 1) :
    ‖sweepDiagonal step phase‖ ≤ 1 := by
  rw [norm_sweepDiagonal, div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := S)), one_mul]
  calc
    _ ≤ ∑ t, ‖phase t * phase (step t)‖ := norm_sum_le _ _
    _ = _ := by simp [unit]

omit [Fintype S] [Nonempty S] in
private theorem phase_eq_one_of_inverting_odd_returns (step : S → S) (phase : S → ℂ)
    (returns : ∀ t, ∃ k : ℕ, (step^[2 * k + 1]) t = t) (N : ℕ)
    (odd : Odd N) (period : ∀ t, phase t ^ N = 1)
    (inverse : ∀ t, phase t * phase (step t) = 1) :
    ∀ t, phase t = 1 := by
  have flip (t : S) : phase (step t) = (phase t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm]
    exact inverse t
  have even (k : ℕ) (t : S) : phase ((step^[2 * k]) t) = phase t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
      change phase (step (step ((step^[2 * k]) t))) = _
      rw [flip, flip, inv_inv, ih]
  intro t
  obtain ⟨k, hk⟩ := returns t
  have self : phase t = (phase t)⁻¹ := by
    conv_lhs => rw [← hk]
    change phase ((step^[Nat.succ (2 * k)]) t) = _
    rw [Function.iterate_succ_apply', flip, even]
  have square : phase t ^ 2 = 1 := by
    have h := inverse t
    rw [flip, ← self] at h
    simpa only [pow_two] using h
  have hp := period t
  obtain ⟨n, hn⟩ := odd
  rw [hn, pow_add, pow_mul, square, one_pow, pow_one, one_mul] at hp
  exact hp

/-- A nonzero total two-step readout forces an intermediate modulus
when no position has all its phases equal to one. -/
theorem exists_intermediate_sweepDiagonal [Fintype X] (step : S → S) (phase : X → S → ℂ)
    (returns : ∀ t, ∃ k : ℕ, (step^[2 * k + 1]) t = t) (N : ℕ)
    (odd : Odd N) (period : ∀ x t, phase x t ^ N = 1)
    (trivial : ∀ x, ∃ t, phase x t * phase x (step t) = 1)
    (nontrivial : ∀ x, ∃ t, phase x t ≠ 1)
    (trace : (∑ x, sweepDiagonal step (phase x)) ≠ 0) :
    ∃ x, 0 < ‖sweepDiagonal step (phase x)‖ ∧ ‖sweepDiagonal step (phase x)‖ < 1 := by
  have unit (x : X) (t : S) : ‖phase x t‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, odd.pos, period x t⟩).norm_eq_one
  have strict (x : X) : ‖sweepDiagonal step (phase x)‖ < 1 := by
    refine lt_of_le_of_ne (sweepDiagonal_norm_le_one step (phase x) (unit x)) ?_
    intro saturation
    have full : ‖∑ t, phase x t * phase x (step t)‖ = Fintype.card S := by
      rw [norm_sweepDiagonal, div_eq_one_iff_eq (by exact_mod_cast
        (Fintype.card_pos (α := S)).ne')] at saturation
      exact saturation
    obtain ⟨t₀, ht₀⟩ := trivial x
    have inverse (t : S) : phase x t * phase x (step t) = 1 := by
      rw [← ht₀]
      exact eq_of_norm_sum_eq_card _ (fun t => by simp [unit]) full t t₀
    obtain ⟨t, ht⟩ := nontrivial x
    exact ht (phase_eq_one_of_inverting_odd_returns step (phase x) returns N odd (period x) inverse t)
  by_contra absent
  apply trace
  apply Finset.sum_eq_zero
  intro x _
  by_contra ne
  exact absent ⟨x, norm_pos_iff.mpr ne, strict x⟩

end SymPlGH.TwoSorted
