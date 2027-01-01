module

public import SymPlGH.Core.Finite.FiniteGroupQuadraticDerivative
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.List.Pairwise
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Fourth multiplicative differences on Boolean groups

This is the first source implication. The phase is
represented in a commutative group of nonzero values, so every
division is total and no analytic branch of a logarithm is used.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A C : Type*} [AddCommGroup A] [CommGroup C]

/-- One multiplicative difference, with the translated value first. -/
def groupFirstDerivative (q : A → C) (a x : A) : C :=
  q (x + a) / q x

/-- The third difference in three ordered directions. -/
def groupThirdDerivative (q : A → C) (a b c x : A) : C :=
  groupFirstDerivative
    (groupFirstDerivative
      (groupFirstDerivative q c) b) a x

/-- The fourth difference is the derivative of the third in a
fourth direction. -/
def groupFourthDerivative (q : A → C)
    (a b c d x : A) : C :=
  groupFirstDerivative
    (groupThirdDerivative q a b c) d x

/-- First derivatives commute. -/
theorem groupFirstDerivative_comm
    (q : A → C) (a b x : A) :
    groupFirstDerivative
        (groupFirstDerivative q b) a x =
      groupFirstDerivative
        (groupFirstDerivative q a) b x := by
  simp only [groupFirstDerivative]
  rw [show x + a + b = x + b + a by abel]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  group
  ac_rfl

/-- The first derivative along `a + b` is a product of derivatives. -/
theorem groupFirstDerivative_add
    (q : A → C) (a b x : A) :
    groupFirstDerivative q (a + b) x =
      groupFirstDerivative q a x *
        groupFirstDerivative q b (x + a) := by
  simp only [groupFirstDerivative]
  rw [show x + (a + b) = x + a + b by abel]
  simp only [div_eq_mul_inv]
  calc
    q (x + a + b) * (q x)⁻¹ =
        (q (x + a) * (q (x + a))⁻¹) *
          (q (x + a + b) * (q x)⁻¹) := by simp
    _ = _ := by ac_rfl

/-- The first derivative along zero is one. -/
theorem groupFirstDerivative_zero
    (q : A → C) (x : A) :
    groupFirstDerivative q 0 x = 1 := by
  simp [groupFirstDerivative]

/-- A vanishing fourth difference makes every third difference
independent of its base point. -/
theorem groupThirdDerivative_constant
    (q : A → C)
    (hfour : ∀ a b c d x,
      groupFourthDerivative q a b c d x = 1)
    (a b c x : A) :
    groupThirdDerivative q a b c x =
      groupThirdDerivative q a b c 0 := by
  have h := hfour a b c x 0
  simp only [groupFourthDerivative,
    groupFirstDerivative, zero_add] at h
  have h' := congrArg
    (fun value : C => value *
      groupThirdDerivative q a b c 0) h
  simpa [div_eq_mul_inv] using h'

/-- The constant third difference is multiplicative in its first
direction. -/
theorem groupThirdDerivative_add_first
    (q : A → C)
    (hfour : ∀ a b c d x,
      groupFourthDerivative q a b c d x = 1)
    (a a' b c : A) :
    groupThirdDerivative q (a + a') b c 0 =
      groupThirdDerivative q a b c 0 *
        groupThirdDerivative q a' b c 0 := by
  let F := groupFirstDerivative
    (groupFirstDerivative q c) b
  change groupFirstDerivative F (a + a') 0 = _
  rw [groupFirstDerivative_add]
  simp only [zero_add]
  change groupThirdDerivative q a b c 0 *
      groupThirdDerivative q a' b c a = _
  rw [groupThirdDerivative_constant q hfour a' b c a]

/-- The third derivative is symmetric in its first two directions. -/
theorem groupThirdDerivative_swap_first_second
    (q : A → C) (a b c x : A) :
    groupThirdDerivative q a b c x =
      groupThirdDerivative q b a c x := by
  exact groupFirstDerivative_comm
    (groupFirstDerivative q c) a b x

/-- The third derivative is symmetric in its last two directions. -/
theorem groupThirdDerivative_swap_second_third
    (q : A → C) (a b c x : A) :
    groupThirdDerivative q a b c x =
      groupThirdDerivative q a c b x := by
  have hfunctions :
      groupFirstDerivative (groupFirstDerivative q c) b =
        groupFirstDerivative (groupFirstDerivative q b) c := by
    funext y
    exact groupFirstDerivative_comm q b c y
  simp only [groupThirdDerivative, hfunctions]

/-- With vanishing fourth derivative, the third derivative at zero turns a sum in its second
    direction into a product. -/
theorem groupThirdDerivative_add_second
    (q : A → C)
    (hfour : ∀ a b c d x,
      groupFourthDerivative q a b c d x = 1)
    (a b b' c : A) :
    groupThirdDerivative q a (b + b') c 0 =
      groupThirdDerivative q a b c 0 *
        groupThirdDerivative q a b' c 0 := by
  rw [groupThirdDerivative_swap_first_second q a (b + b') c 0,
    groupThirdDerivative_add_first q hfour]
  rw [groupThirdDerivative_swap_first_second q b a c 0,
    groupThirdDerivative_swap_first_second q b' a c 0]

/-- With vanishing fourth derivative, the third derivative at zero turns a sum in its third
    direction into a product. -/
theorem groupThirdDerivative_add_third
    (q : A → C)
    (hfour : ∀ a b c d x,
      groupFourthDerivative q a b c d x = 1)
    (a b c c' : A) :
    groupThirdDerivative q a b (c + c') 0 =
      groupThirdDerivative q a b c 0 *
        groupThirdDerivative q a b c' 0 := by
  rw [groupThirdDerivative_swap_second_third q a b (c + c') 0,
    groupThirdDerivative_add_second q hfour]
  rw [groupThirdDerivative_swap_second_third q a c b 0,
    groupThirdDerivative_swap_second_third q a c' b 0]

/-- On an exponent-two source, the trilinear third difference is
itself a sign, expressed here without choosing a square root. -/
theorem groupThirdDerivative_sq_eq_one_boolean
    (q : A → C)
    (htwo : ∀ a : A, a + a = 0)
    (hfour : ∀ a b c d x,
      groupFourthDerivative q a b c d x = 1)
    (a b c : A) :
    groupThirdDerivative q a b c 0 ^ 2 = 1 := by
  have h := groupThirdDerivative_add_first q hfour a a b c
  simp only [htwo a, groupThirdDerivative,
    groupFirstDerivative_zero] at h
  simpa only [groupThirdDerivative, pow_two] using h.symm

end SymPlGH.Core
