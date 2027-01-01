module

public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Root-of-unity bound for a finite-group quadratic phase

For a normalized phase on a finite abelian group with bicharacter
polarization, every value has order dividing twice the group
cardinality. This bound is uniform for each fixed local palette
signature and avoids choosing logarithms or excluding even groups.
The result is algebraic and does not evaluate a quadratic sum.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A C : Type*} [AddCommGroup A] [CommGroup C]
variable (q : A → C) (hqzero : q 0 = 1)
include hqzero

private theorem polar_zero_left (x : A) :
    groupPolar q 0 x = 1 := by
  simp [groupPolar, hqzero]

private theorem polar_zero_right (x : A) :
    groupPolar q x 0 = 1 := by
  simp [groupPolar, hqzero]

private theorem polar_neg_left
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (x y : A) :
    groupPolar q (-x) y = (groupPolar q x y)⁻¹ := by
  have h := hleft x (-x) y
  simp only [add_neg_cancel, polar_zero_left q hqzero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem polar_neg_right
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (x y : A) :
    groupPolar q x (-y) = (groupPolar q x y)⁻¹ := by
  have h := hright x y (-y)
  simp only [add_neg_cancel, polar_zero_right q hqzero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem polar_neg_neg
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (x y : A) :
    groupPolar q (-x) (-y) = groupPolar q x y := by
  rw [polar_neg_left q hqzero hleft,
    polar_neg_right q hqzero hright, inv_inv]

/-- The skew ratio of a normalized quadratic table. -/
def groupQuadraticSkewCharacter (x : A) : C :=
  q x / q (-x)

private theorem skew_zero :
    groupQuadraticSkewCharacter q 0 = 1 := by
  simp [groupQuadraticSkewCharacter, hqzero]

private theorem skew_add
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (x y : A) :
    groupQuadraticSkewCharacter q (x + y) =
      groupQuadraticSkewCharacter q x *
        groupQuadraticSkewCharacter q y := by
  have hplus : q (x + y) =
      groupPolar q x y * (q x * q y) := by
    simp [groupPolar]
  have hminus : q (-(x + y)) =
      groupPolar q (-x) (-y) * (q (-x) * q (-y)) := by
    have h := groupPolar q (-x) (-y)
    have harg : -x + -y = -(x + y) := by abel
    rw [← harg]
    simp [groupPolar]
  unfold groupQuadraticSkewCharacter
  rw [hplus, hminus,
    polar_neg_neg q hqzero hleft hright]
  simp only [div_eq_mul_inv, mul_inv_rev]
  group; simp [mul_assoc, mul_comm, mul_left_comm]

private theorem polar_nsmul_left
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (n : ℕ) (x y : A) :
    groupPolar q (n • x) y =
      (groupPolar q x y) ^ n := by
  induction n with
  | zero =>
      simpa using polar_zero_left q hqzero y
  | succ n ih =>
      rw [succ_nsmul, hleft, ih, pow_succ]

private theorem skew_nsmul
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (n : ℕ) (x : A) :
    groupQuadraticSkewCharacter q (n • x) =
      (groupQuadraticSkewCharacter q x) ^ n := by
  induction n with
  | zero =>
      simpa using skew_zero q hqzero
  | succ n ih =>
      rw [succ_nsmul, skew_add q hqzero hleft hright, ih,
        pow_succ]

private theorem square_eq_polar_mul_skew
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z)
    (x : A) :
    q x ^ 2 = groupPolar q x x *
      groupQuadraticSkewCharacter q x := by
  have hneg : groupPolar q x (-x) =
      (groupPolar q x x)⁻¹ :=
    polar_neg_right q hqzero hright x x
  have hpair : q x * q (-x) = groupPolar q x x := by
    have hdef : groupPolar q x (-x) =
        (q x * q (-x))⁻¹ := by
      simp [groupPolar, hqzero]
    rw [hneg] at hdef
    exact inv_injective hdef.symm
  rw [← hpair]
  simp [groupQuadraticSkewCharacter, pow_two,
    div_eq_mul_inv]
  group; simp [mul_assoc]

/-- A normalized bicharacter-quadratic phase at `x` has order
dividing `2n` as soon as `n • x = 0`. No annihilator for unrelated
group elements is needed. -/
theorem groupQuadraticPhase_pow_two_of_nsmul_eq_zero
    (n : ℕ) (x : A) (hkill : n • x = 0)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (hright : ∀ x y z,
      groupPolar q x (y + z) =
        groupPolar q x y * groupPolar q x z) :
    q x ^ (2 * n) = 1 := by
  have hpolar : (groupPolar q x x) ^ n = 1 := by
    rw [← polar_nsmul_left q hqzero hleft n x x, hkill]
    exact polar_zero_left q hqzero x
  have hskew : (groupQuadraticSkewCharacter q x) ^ n = 1 := by
    rw [← skew_nsmul q hqzero hleft hright n x, hkill]
    exact skew_zero q hqzero
  have hsquare := congrArg (fun value : C => value ^ n)
    (square_eq_polar_mul_skew q hqzero hright x)
  rw [mul_pow, hpolar, hskew, one_mul] at hsquare
  simpa only [← pow_mul] using hsquare

end SymPlGH.Core
