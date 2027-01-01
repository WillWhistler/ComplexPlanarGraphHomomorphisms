module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar
/-!
# Connecting quadratic-coset phases to the derivative Gram criterion

The group-copy terminal criterion represents a unit-modulus phase as
a complex-valued function. The derivative Gram algebra works in a
commutative group of nonzero values. The unit group of `ℂ` supplies
that bridge without assuming odd group order or taking logarithms.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- Regard a unit-modulus quadratic phase as a function into the
multiplicative unit group of the exact complex values. -/
noncomputable def GroupCopyQuadraticPhase.toUnits
    (hphase : GroupCopyQuadraticPhase L phase) : L → ℂˣ :=
  fun x => Units.mk0 (phase x) (hphase.ne_zero x)

/-- The unit of a phase value is that value. -/
@[simp] theorem GroupCopyQuadraticPhase.toUnits_val
    (hphase : GroupCopyQuadraticPhase L phase)
    (x : L) :
    (hphase.toUnits x).val = phase x := rfl

/-- The multiplicative-unit polarization is exactly the complex
polarization specified by the terminal criterion. -/
theorem GroupCopyQuadraticPhase.groupPolar_toUnits_val
    (hphase : GroupCopyQuadraticPhase L phase)
    (x y : L) :
    (groupPolar hphase.toUnits x y).val =
      groupCopyPolarization L phase x y := by
  simp [groupPolar, groupCopyPolarization,
    GroupCopyQuadraticPhase.toUnits]

/-- Every terminal quadratic phase has constant second derivative,
the precise equality case used by the derivative Gram test. -/
theorem GroupCopyQuadraticPhase.secondDerivative_constant
    (hphase : GroupCopyQuadraticPhase L phase) :
    ∀ x y z : L,
      groupSecondDerivative hphase.toUnits x y z =
        groupPolar hphase.toUnits x y := by
  apply (groupSecondDerivative_constant_iff_bicharacter
    hphase.toUnits).2
  constructor
  · intro x y z
    apply Units.val_injective
    simpa only [hphase.groupPolar_toUnits_val, Units.val_mul] using
      hphase.polar_add_left x y z
  · intro x y z
    apply Units.val_injective
    simpa only [hphase.groupPolar_toUnits_val, Units.val_mul] using
      hphase.polar_add_right x y z

end SymPlGH.Core
