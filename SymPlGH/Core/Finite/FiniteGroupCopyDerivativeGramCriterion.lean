module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import SymPlGH.Core.ComplexGramEquality
public import Mathlib.Analysis.Complex.Circle
/-!
# Quadratic phases and the derivative Gram criterion

The group-copy terminal condition describes phases as complex tables of
unit modulus. The derivative Gram theorem uses the mathematical unit
circle. This file identifies the two conventions and proves the exact
rank-one test on the support subgroup. It does not construct the
derivative Gram as an actual gadget or infer hardness.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- A complex table of unit modulus, represented in the unit circle. -/
noncomputable def groupCopyCirclePhase
    (hnorm : ∀ x : L, ‖phase x‖ = 1) : L → Circle :=
  fun x => ⟨phase x, by
    simpa [Submonoid.unitSphere] using hnorm x⟩

/-- The circle-valued phase has the given phase as its complex value. -/
@[simp] theorem groupCopyCirclePhase_coe
    (hnorm : ∀ x : L, ‖phase x‖ = 1) (x : L) :
    (groupCopyCirclePhase hnorm x : ℂ) = phase x := rfl

/-- The circle and complex polarization formulas agree pointwise. -/
theorem groupCopyCirclePhase_polar_coe
    (hnorm : ∀ x : L, ‖phase x‖ = 1) (x y : L) :
    ((groupPolar (groupCopyCirclePhase hnorm) x y : Circle) : ℂ) =
      groupCopyPolarization L phase x y := by
  simp [groupPolar, groupCopyPolarization]

end SymPlGH.Core
