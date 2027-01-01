module

public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import Mathlib.Tactic.Group
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Translation of a normalized quadratic phase

The normalized translate `q(a+x)/q(a)` has polarization equal to the
second derivative of `q` at `a`. Thus if `q` has constant second
derivatives, translation preserves its bicharacter polarization.
This algebraic fact works in any commutative multiplicative group.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A C : Type*} [AddCommGroup A] [CommGroup C]

/-- Normalize a phase table after translating its argument. -/
def groupShiftPhase (q : A → C) (a : A) (x : A) : C :=
  q (a + x) / q a

/-- The shifted phase at zero is one. -/
@[simp] theorem groupShiftPhase_zero (q : A → C) (a : A) :
    groupShiftPhase q a 0 = 1 := by
  simp [groupShiftPhase]

/-- The translated polarization is the second derivative at the
translation point. -/
theorem groupPolar_shiftPhase
    (q : A → C) (a x y : A) :
    groupPolar (groupShiftPhase q a) x y =
      groupSecondDerivative q x y a := by
  simp only [groupPolar, groupShiftPhase, groupSecondDerivative,
    add_assoc, div_eq_mul_inv, mul_inv_rev]
  group; ac_rfl

/-- Constant second derivatives make every normalized translate
quadratic with the same polarization. -/
theorem groupPolar_shiftPhase_eq
    (q : A → C)
    (hconstant : ∀ x y z,
      groupSecondDerivative q x y z = groupPolar q x y)
    (a x y : A) :
    groupPolar (groupShiftPhase q a) x y =
      groupPolar q x y := by
  rw [groupPolar_shiftPhase, hconstant]

/-- Bicharacter polarizations survive normalized translation. -/
theorem groupShiftPhase_bicharacter
    (q : A → C)
    (hquadratic :
      (∀ x y z, groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z) ∧
      (∀ x y z, groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z))
    (a : A) :
    (∀ x y z,
      groupPolar (groupShiftPhase q a) (x + y) z =
        groupPolar (groupShiftPhase q a) x z *
          groupPolar (groupShiftPhase q a) y z) ∧
    (∀ x y z,
      groupPolar (groupShiftPhase q a) x (y + z) =
        groupPolar (groupShiftPhase q a) x y *
          groupPolar (groupShiftPhase q a) x z) := by
  have hconstant :=
    (groupSecondDerivative_constant_iff_bicharacter q).mpr hquadratic
  constructor
  · intro x y z
    rw [groupPolar_shiftPhase_eq q hconstant,
      groupPolar_shiftPhase_eq q hconstant,
      groupPolar_shiftPhase_eq q hconstant]
    exact hquadratic.1 x y z
  · intro x y z
    rw [groupPolar_shiftPhase_eq q hconstant,
      groupPolar_shiftPhase_eq q hconstant,
      groupPolar_shiftPhase_eq q hconstant]
    exact hquadratic.2 x y z

end SymPlGH.Core
