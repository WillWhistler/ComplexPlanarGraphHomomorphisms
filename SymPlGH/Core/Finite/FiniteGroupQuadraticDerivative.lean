module

public import Mathlib.Algebra.Group.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Batteries.Tactic.SeqFocus

/-!
# The multiplicative quadratic derivative on an abelian group

This is the algebraic equality case in the derivative Gram test for
the one-sort group-copy theorem. It works for every abelian group,
including groups of even exponent, and every commutative group of
nonzero phase values. Finiteness and unitarity are unnecessary for
this identity.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A C : Type*} [AddCommGroup A] [CommGroup C]

/-- Polarization of a nonzero phase table. -/
def groupPolar (q : A → C) (a b : A) : C :=
  q (a + b) / (q a * q b)

/-- Its second multiplicative derivative. -/
def groupSecondDerivative (q : A → C) (a b x : A) : C :=
  q x / q (x + a) / q (x + b) * q (x + a + b)

/-- The multiplicative polar form of a function on an abelian group is symmetric. -/
theorem groupPolar_comm (q : A → C) (a b : A) :
    groupPolar q a b = groupPolar q b a := by
  simp only [groupPolar, add_comm, mul_comm]

/-- A second derivative is the ratio of two consecutive polar values. -/
theorem groupSecondDerivative_eq_polar_ratio
    (q : A → C) (a b x : A) :
    groupSecondDerivative q a b x =
      groupPolar q (x + a) b / groupPolar q x b := by
  simp only [groupSecondDerivative, groupPolar, add_assoc]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  calc
    q x * (q (x + a))⁻¹ * (q (x + b))⁻¹ * q (x + (a + b)) =
        (q x * (q (x + a))⁻¹ * (q (x + b))⁻¹ *
          q (x + (a + b))) * ((q b)⁻¹ * q b) := by simp
    _ = _ := by ac_rfl

/-- Constant second derivatives are equivalent to multiplicativity of
the polarization in its first argument. Commutativity then supplies
the second argument, giving precisely a bicharacter. -/
theorem groupSecondDerivative_constant_iff_bicharacter
    (q : A → C) :
    (∀ a b x, groupSecondDerivative q a b x = groupPolar q a b) ↔
      (∀ a b c, groupPolar q (a + b) c =
        groupPolar q a c * groupPolar q b c) ∧
      (∀ a b c, groupPolar q a (b + c) =
        groupPolar q a b * groupPolar q a c) := by
  constructor
  · intro h
    have hleft : ∀ a b c, groupPolar q (a + b) c =
        groupPolar q a c * groupPolar q b c := by
      intro a b c
      have hratio := groupSecondDerivative_eq_polar_ratio q b c a
      rw [h b c a] at hratio
      calc
        groupPolar q (a + b) c =
            (groupPolar q (a + b) c / groupPolar q a c) *
              groupPolar q a c := by simp
        _ = groupPolar q b c * groupPolar q a c := by
          rw [← hratio]
        _ = groupPolar q a c * groupPolar q b c := mul_comm _ _
    refine ⟨hleft, ?_⟩
    intro a b c
    calc
      groupPolar q a (b + c) = groupPolar q (b + c) a :=
        groupPolar_comm q _ _
      _ = groupPolar q b a * groupPolar q c a := hleft b c a
      _ = groupPolar q a b * groupPolar q a c := by
        rw [groupPolar_comm q b a, groupPolar_comm q c a]
  · rintro ⟨hleft, _⟩ a b x
    rw [groupSecondDerivative_eq_polar_ratio, hleft x a b]
    simp

/-- Under the usual normalization, the constant in the derivative
identity is the derivative at the origin itself. -/
theorem groupSecondDerivative_zero
    (q : A → C) (hq : q 0 = 1) (a b : A) :
    groupSecondDerivative q a b 0 = groupPolar q a b := by
  simp [groupSecondDerivative, groupPolar, hq, div_eq_mul_inv,
    mul_comm]

end SymPlGH.Core
