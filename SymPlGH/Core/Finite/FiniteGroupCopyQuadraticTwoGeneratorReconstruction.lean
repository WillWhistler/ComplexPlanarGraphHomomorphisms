module

public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGram
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Quadratic phases on cyclic and two-generator blocks

A normalized finite-group quadratic phase is determined on a cyclic
generator by its value and self-polarization. On two generators the
cross-polarization supplies the remaining data. The binomial
exponent remains valid at even order, where the generator value
cannot generally be inferred from the Gram entry alone.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- Reassemble a phase from its polarization without discarding the
normalizing values of the summands. -/
theorem GroupCopyQuadraticPhase.phase_add
    (hphase : GroupCopyQuadraticPhase L phase)
    (x y : L) :
    phase (x + y) =
      phase x * phase y * groupCopyPolarization L phase x y := by
  have hnonzero : phase x * phase y ≠ 0 :=
    mul_ne_zero (hphase.ne_zero x) (hphase.ne_zero y)
  simp only [groupCopyPolarization]
  calc
    phase (x + y) =
        phase (x + y) / (phase x * phase y) *
          (phase x * phase y) :=
      (div_mul_cancel₀ _ hnonzero).symm
    _ = _ := by ring

/-- The self-polarization exponent in a positive multiple. -/
theorem GroupCopyQuadraticPhase.polar_nsmul_left
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (x y : L) :
    groupCopyPolarization L phase (n • x) y =
      groupCopyPolarization L phase x y ^ n := by
  induction n with
  | zero =>
      simp [groupCopyPolarization, hphase.at_zero,
        hphase.ne_zero y]
  | succ n ih =>
      rw [succ_nsmul, hphase.polar_add_left, ih, pow_succ]

/-- The corresponding exponent in the right argument. -/
theorem GroupCopyQuadraticPhase.polar_nsmul_right
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (x y : L) :
    groupCopyPolarization L phase x (n • y) =
      groupCopyPolarization L phase x y ^ n := by
  induction n with
  | zero =>
      simp [groupCopyPolarization, hphase.at_zero,
        hphase.ne_zero x]
  | succ n ih =>
      rw [succ_nsmul, hphase.polar_add_right, ih, pow_succ]

/-- The exact cyclic phase formula, including the even-primary
binomial self-polarization term. -/
theorem GroupCopyQuadraticPhase.phase_nsmul
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (x : L) :
    phase (n • x) = phase x ^ n *
      groupCopyPolarization L phase x x ^ (n.choose 2) := by
  induction n with
  | zero => simp [hphase.at_zero]
  | succ n ih =>
      rw [succ_nsmul, hphase.phase_add,
        ih, hphase.polar_nsmul_left]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      simp only [pow_succ, pow_add]
      ring

end SymPlGH.Core
