module

public import SymPlGH.Core.Finite.FiniteKernelIntersection
public import Mathlib.GroupTheory.Torsion
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd

/-!
# Finite tests for saturated torus relations

A Laurent monomial takes torsion values on every table of a family
exactly when it does so on finitely many selected tables. This uses
the quotient of the coefficient unit group by its torsion subgroup.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

variable {I G : Type*} [Fintype I] [CommGroup G]

/-- The Laurent character with exponent vector e on the table A. -/
def torusCharacter (e : I → ℤ) : (I → G) →* G where
  toFun A := ∏ i, A i ^ e i
  map_one' := by simp
  map_mul' A B := by simp [mul_zpow, Finset.prod_mul_distrib]

/-- The torus character of a unit exponent vector at `i` is the `i`-th coordinate. -/
theorem torusCharacter_single [DecidableEq I] (A : I → G) (i : I) :
    torusCharacter (Pi.single i (1 : ℤ)) A = A i := by
  change (∏ h, A h ^ (Pi.single i (1 : ℤ) : I → ℤ) h) = A i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne, zpow_zero]
  · simp

/-- The torus character of a difference of exponents is the quotient of the characters. -/
theorem torusCharacter_sub (e f : I → ℤ) (A : I → G) :
    torusCharacter (e - f) A = torusCharacter e A / torusCharacter f A := by
  change (∏ i, A i ^ (e i - f i)) = (∏ i, A i ^ e i) / (∏ i, A i ^ f i)
  simp only [zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

/-- For a fixed point, evaluation is linear in the integer exponents
when the target unit group is written additively. -/
def torusExponentMap (A : I → G) : (I → ℤ) →ₗ[ℤ] Additive G :=
  AddMonoidHom.toIntLinearMap {
    toFun e := Additive.ofMul (torusCharacter e A)
    map_zero' := by
      change Additive.ofMul (∏ i : I, A i ^ (0 : ℤ)) = 0
      simp
    map_add' e f := by
      change Additive.ofMul (∏ i : I, A i ^ (e i + f i)) =
        Additive.ofMul ((∏ i : I, A i ^ e i) * (∏ i : I, A i ^ f i))
      simp only [zpow_add, Finset.prod_mul_distrib]
  }

/-- The linear map sending an integer exponent vector to the class of `∏ A i ^ n i` modulo torsion. -/
def torsionTest (A : I → G) :
    (I → ℤ) →ₗ[ℤ] (Additive G ⧸ AddCommGroup.torsion (Additive G)) :=
  (AddMonoidHom.toIntLinearMap
    (QuotientAddGroup.mk' (AddCommGroup.torsion (Additive G)))).comp (torusExponentMap A)

/-- The torsion test vanishes exactly when the torus character has finite order. -/
theorem torsionTest_eq_zero_iff (e : I → ℤ) (A : I → G) :
    torsionTest A e = 0 ↔ IsOfFinOrder (torusCharacter e A) := by
  change QuotientAddGroup.mk' _ (Additive.ofMul (torusCharacter e A)) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff _

/-- A finite roster of original tables suffices for all integer
characters, even when the total original family is infinite. -/
theorem exists_finset_saturated_torus_tests (S : Set (I → G)) :
    ∃ T : Finset S,
      ∀ e : I → ℤ,
        (∀ A ∈ T, IsOfFinOrder (torusCharacter e A.val)) ↔
          (∀ A ∈ S, IsOfFinOrder (torusCharacter e A)) := by
  let _ : HasUniqueDiv (Additive G ⧸ AddCommGroup.torsion (Additive G)) :=
    ⟨fun _ nz x y eq =>
      eq_of_nsmul_eq_nsmul_of_addCommute nz (show AddCommute x y from add_comm x y) eq⟩
  obtain ⟨T, tests⟩ := exists_finset_commonKernel (fun A : S => torsionTest A.val)
  refine ⟨T, fun e => ?_⟩
  simp only [← torsionTest_eq_zero_iff]
  rw [tests]
  exact ⟨fun h A member => h ⟨A, member⟩, fun h A => h A.val A.property⟩

end SymPlGH
