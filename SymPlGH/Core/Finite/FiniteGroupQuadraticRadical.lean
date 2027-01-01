module

public import SymPlGH.Core.Finite.FiniteGroupQuadraticRootUnity
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The radical and cancellation of a finite quadratic phase

The radical of a bicharacter polarization is an additive subgroup. A
quadratic phase restricts to a character there. If that character is
nontrivial, the exact quadratic sum vanishes by translating its index.
This is the first algebraic step of the exact group-copy Gauss evaluator;
no claim about an algorithm or quotient decomposition is made here.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]

/-- The radical of a normalized phase's bicharacter polarization. -/
def groupQuadraticRadical (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z) : AddSubgroup A where
  carrier := {x | ∀ y, groupPolar q x y = 1}
  zero_mem' := by
    intro y
    simp [groupPolar, hqzero]
  add_mem' := by
    intro x y hx hy z
    rw [hleft x y z, hx z, hy z, one_mul]
  neg_mem' := by
    intro x hx z
    have h := hleft x (-x) z
    have hzero : groupPolar q 0 z = 1 := by
      simp [groupPolar, hqzero]
    rw [add_neg_cancel, hzero, hx z, one_mul] at h
    exact h.symm

/-- For a phase with `q 0 = 1` and bimultiplicative polar form, an element lies in the radical
    exactly when its polar pairing with every element is one. -/
@[simp] theorem mem_groupQuadraticRadical_iff
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    (x : A) :
    x ∈ groupQuadraticRadical q hqzero hleft ↔
      ∀ y, groupPolar q x y = 1 := Iff.rfl

/-- The restriction of a quadratic phase to its radical is a
character, expressed without choosing a character presentation. -/
theorem groupQuadraticRadical_phase_add
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    {r : A} (hr : r ∈ groupQuadraticRadical q hqzero hleft)
    (a : A) : q (a + r) = q a * q r := by
  have h : groupPolar q a r = 1 := by
    rw [groupPolar_comm]
    exact hr a
  exact div_eq_one.mp h

/-- The exact radical restriction as a multiplicative character. -/
def groupQuadraticRadicalCharacter
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z) :
    AddChar (groupQuadraticRadical q hqzero hleft) Circle where
  toFun x := q x.val
  map_zero_eq_one' := hqzero
  map_add_eq_mul' := by
    intro x y
    exact groupQuadraticRadical_phase_add q hqzero hleft y.property x.val

/-- A nontrivial radical character makes the whole exact quadratic
sum vanish, including its complex phase. -/
theorem groupQuadraticSum_zero_of_radical_phase_ne_one
    [Fintype A]
    (q : A → Circle) (hqzero : q 0 = 1)
    (hleft : ∀ x y z,
      groupPolar q (x + y) z =
        groupPolar q x z * groupPolar q y z)
    {r : A} (hr : r ∈ groupQuadraticRadical q hqzero hleft)
    (hrphase : q r ≠ 1) :
    (∑ a : A, (q a : ℂ)) = 0 := by
  classical
  let S : ℂ := ∑ a : A, (q a : ℂ)
  have hshift : (∑ a : A, (q (a + r) : ℂ)) = S := by
    simpa only [S] using
      (Fintype.sum_equiv (Equiv.addRight r)
        (fun a : A => (q (a + r) : ℂ))
        (fun a : A => (q a : ℂ)) (fun _ => rfl))
  have hprod : S * (q r : ℂ) = S := by
    calc
      S * (q r : ℂ) =
          ∑ a : A, (q a : ℂ) * (q r : ℂ) := by
            dsimp [S]
            rw [Finset.sum_mul]
      _ = ∑ a : A, (q (a + r) : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [groupQuadraticRadical_phase_add q hqzero hleft hr]
        rfl
      _ = S := hshift
  exact eq_zero_of_mul_eq_self_right
    (by intro h; exact hrphase (Circle.coe_injective (by simpa using h))) hprod

end SymPlGH.Core
