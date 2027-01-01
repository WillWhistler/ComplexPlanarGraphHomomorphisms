module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure

/-!
# Inverse and quotient of finite-group quadratic phases

The reciprocal of a unit-modulus quadratic phase has the inverse
polarization. Consequently a pointwise quotient of two normalized
quadratic phases is quadratic. These are exact algebraic identities;
no choice of square root or Gauss-sum normalization is involved.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A}

/-- Taking a nonzero phase pointwise inverse also inverts its
polarization. -/
theorem groupCopyPolarization_inv
    (phase : L → ℂ)
    (hphase : ∀ x, phase x ≠ 0)
    (x y : L) :
    groupCopyPolarization L (fun z => (phase z)⁻¹) x y =
      (groupCopyPolarization L phase x y)⁻¹ := by
  unfold groupCopyPolarization
  field_simp [hphase x, hphase y, hphase (x + y)]

/-- The reciprocal of a normalized unit quadratic phase is again
normalized and quadratic. -/
theorem GroupCopyQuadraticPhase.inv
    {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase) :
    GroupCopyQuadraticPhase L (fun x => (phase x)⁻¹) := by
  constructor
  · simp [hphase.at_zero]
  · intro x
    simp [hphase.norm_one x]
  · intro x y z
    rw [groupCopyPolarization_inv phase hphase.ne_zero,
      groupCopyPolarization_inv phase hphase.ne_zero,
      groupCopyPolarization_inv phase hphase.ne_zero,
      hphase.polar_add_left]
    simp only [mul_inv_rev]
    ac_rfl
  · intro x y z
    rw [groupCopyPolarization_inv phase hphase.ne_zero,
      groupCopyPolarization_inv phase hphase.ne_zero,
      groupCopyPolarization_inv phase hphase.ne_zero,
      hphase.polar_add_right]
    simp only [mul_inv_rev]
    ac_rfl

/-- Pointwise division of normalized unit quadratic phases preserves
their exact bicharacter law. -/
theorem GroupCopyQuadraticPhase.div
    {phase psi : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (hpsi : GroupCopyQuadraticPhase L psi) :
    GroupCopyQuadraticPhase L (fun x => phase x / psi x) := by
  simpa only [div_eq_mul_inv] using hphase.mul hpsi.inv

end SymPlGH.Core
