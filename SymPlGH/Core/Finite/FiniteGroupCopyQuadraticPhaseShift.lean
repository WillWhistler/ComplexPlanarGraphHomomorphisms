module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticDerivativeBridge
public import SymPlGH.Core.Finite.FiniteGroupQuadraticShift

/-!
# Affine translation of a group-copy quadratic phase

Restricting a quadratic-coset mark to an affine solution set shifts
its local phase by a fixed supported point. After dividing by the
phase at that point, the result is again normalized and quadratic.
The scalar removed by division must be tracked separately in a
global evaluator.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- Shift a complex phase table and normalize it at the new origin. -/
noncomputable def groupCopyShiftPhase
    (phase : L → ℂ) (a x : L) : ℂ :=
  phase (a + x) / phase a

/-- The shifted phase at zero is one. -/
@[simp] theorem groupCopyShiftPhase_zero
    (hphase : GroupCopyQuadraticPhase L phase) (a : L) :
    groupCopyShiftPhase phase a 0 = 1 := by
  simp [groupCopyShiftPhase, hphase.ne_zero a]

/-- The translated complex phase is the complex value of the generic
translated unit-group phase. -/
theorem GroupCopyQuadraticPhase.shift_toUnits_val
    (hphase : GroupCopyQuadraticPhase L phase) (a x : L) :
    (groupShiftPhase hphase.toUnits a x).val =
      groupCopyShiftPhase phase a x := by
  simp [groupShiftPhase, groupCopyShiftPhase]

/-- Polarization of the translated complex phase is the complex
value of the translated unit-group polarization. -/
theorem GroupCopyQuadraticPhase.shift_polar_toUnits_val
    (hphase : GroupCopyQuadraticPhase L phase) (a x y : L) :
    (groupPolar (groupShiftPhase hphase.toUnits a) x y).val =
      groupCopyPolarization L (groupCopyShiftPhase phase a) x y := by
  simp [groupPolar, groupCopyPolarization,
    hphase.shift_toUnits_val]

/-- A normalized affine translate of a quadratic phase is still a
unit-modulus quadratic phase on the same subgroup. -/
theorem GroupCopyQuadraticPhase.shift
    (hphase : GroupCopyQuadraticPhase L phase) (a : L) :
    GroupCopyQuadraticPhase L (groupCopyShiftPhase phase a) := by
  let u := hphase.toUnits
  have hbits :=
    (groupSecondDerivative_constant_iff_bicharacter u).mp
      hphase.secondDerivative_constant
  have hshift := groupShiftPhase_bicharacter u hbits a
  constructor
  · exact groupCopyShiftPhase_zero hphase a
  · intro x
    simp [groupCopyShiftPhase,
      hphase.norm_one]
  · intro x y z
    have h := hshift.1 x y z
    apply congrArg (fun t : ℂˣ => t.val) at h
    simpa only [u, hphase.shift_polar_toUnits_val,
      Units.val_mul] using h
  · intro x y z
    have h := hshift.2 x y z
    apply congrArg (fun t : ℂˣ => t.val) at h
    simpa only [u, hphase.shift_polar_toUnits_val,
      Units.val_mul] using h

end SymPlGH.Core
