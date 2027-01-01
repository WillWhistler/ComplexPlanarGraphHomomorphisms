module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeClasses
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Row pairings in equal-size Hadamard blow-ups

Repeating every column class with the same multiplicity scales the
Hadamard row pairings uniformly. Column phases cancel in the pairing,
so a nonzero pairing identifies proportional rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Matrix

/-- The product of a row with the conjugate of another row. -/
def complexRowPairing {l r : ℕ} (M : Fin l → Fin r → ℂ) (i j : Fin l) : ℂ :=
  ∑ k, M i k * star (M j k)

/-- The rows of a complex Hadamard matrix are orthogonal with pairing `n` on the diagonal. -/
theorem complexRowPairing_hadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hadamard : M.IsHadamard) (i j : Fin n) :
    complexRowPairing M i j = if i = j then (n : ℂ) else 0 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) hadamard.mul_conjTranspose
  simpa [complexRowPairing, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, mul_ite] using h

/-- A unitary complex number is nonzero. -/
theorem nonzero_of_unitary {z : ℂ} (unit : z ∈ unitary ℂ) : z ≠ 0 := by
  intro hz
  have h := Unitary.mul_star_self_of_mem unit
  rw [hz, zero_mul] at h
  exact zero_ne_one h

/-- Column unit factors leave only the two row factors in a pairing. -/
theorem complexRowPairing_gaugeCore {l r : ℕ} (M : Fin l → Fin r → ℂ)
    (left : Fin l → ℂ) (right : Fin r → ℂ)
    (unit : ∀ k, right k ∈ unitary ℂ) (i j : Fin l) :
    complexRowPairing (gaugeCore M left right) i j =
      (left i * star (left j)) * complexRowPairing M i j := by
  unfold complexRowPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  calc
    _ = (left i * star (left j)) * (M i k * star (M j k)) *
          (right k * star (right k)) := by
      simp only [gaugeCore, star_mul]
      ring
    _ = _ := by rw [Unitary.mul_star_self_of_mem (unit k), mul_one]

private theorem sum_along_uniform_fibres {n k m : ℕ} (label : Fin n → Fin k)
    (sameCard : ∀ a, Nat.card {i : Fin n // label i = a} = m) (f : Fin k → ℂ) :
    (∑ i, f (label i)) = (m : ℂ) * ∑ a, f a := by
  classical
  rw [← (Equiv.sigmaFiberEquiv label).sum_comp (fun i => f (label i)), Fintype.sum_sigma,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have fibre (i : {i : Fin n // label i = a}) :
      label (Equiv.sigmaFiberEquiv label ⟨a, i⟩) = a := i.property
  simp only [fibre, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card, sameCard a]

/-- A phased pullback of a square Hadamard matrix whose column fibres
all have the same finite size. Row and column gauges are retained as
part of the supplied representation. -/
structure HadamardBlowup {q : ℕ} (N : Fin q → Fin q → ℂ) where
  order : ℕ
  columnMultiplicity : ℕ
  core : Matrix (Fin order) (Fin order) ℂ
  hadamard : core.IsHadamard
  rowClass : Fin q → Fin order
  columnClass : Fin q → Fin order
  left : Fin q → ℂ
  right : Fin q → ℂ
  leftUnit : ∀ i, left i ∈ unitary ℂ
  rightUnit : ∀ j, right j ∈ unitary ℂ
  columnCard : ∀ a, Nat.card {j : Fin q // columnClass j = a} = columnMultiplicity
  table : ∀ i j, N i j = left i * core (rowClass i) (columnClass j) * right j

namespace HadamardBlowup

variable {q : ℕ} {N : Fin q → Fin q → ℂ}

/-- Every entry of a Hadamard blowup is unitary. -/
theorem entry_unit (B : HadamardBlowup N) (i j : Fin q) : N i j ∈ unitary ℂ := by
  rw [B.table i j]
  exact mul_mem (mul_mem (B.leftUnit i) (B.hadamard.apply_mem _ _)) (B.rightUnit j)

/-- Two rows of a Hadamard blowup in different row classes have complex row pairing `0`. -/
theorem pairing_of_distinct_rows (B : HadamardBlowup N) (i j : Fin q)
    (different : B.rowClass i ≠ B.rowClass j) : complexRowPairing N i j = 0 := by
  have heq : N = gaugeCore (fun i j => B.core (B.rowClass i) (B.columnClass j)) B.left B.right :=
    funext fun i => funext (B.table i)
  rw [heq, complexRowPairing_gaugeCore _ _ _ B.rightUnit]
  unfold complexRowPairing
  rw [sum_along_uniform_fibres B.columnClass B.columnCard
    (fun a => B.core (B.rowClass i) a * star (B.core (B.rowClass j) a))]
  change _ * ((B.columnMultiplicity : ℂ) * complexRowPairing B.core
    (B.rowClass i) (B.rowClass j)) = _
  rw [complexRowPairing_hadamard B.core B.hadamard, ite_eq_right different, mul_zero, mul_zero]

private theorem proportional_of_same_row (B : HadamardBlowup N) (i j : Fin q)
    (same : B.rowClass i = B.rowClass j) : RectRowProportional N i j := by
  have hi := nonzero_of_unitary (B.leftUnit i)
  have hj := nonzero_of_unitary (B.leftUnit j)
  refine ⟨B.left i / B.left j, div_ne_zero hi hj, ?_⟩
  intro k
  rw [B.table i k, B.table j k, same]
  field_simp

/-- In the supplied equal-size Hadamard blow-up, the Gram zero test
agrees with the nonzero-scalar proportional-row classes. -/
theorem rowProportional_iff_pairing_ne_zero (B : HadamardBlowup N) (i j : Fin q) :
    RectRowProportional N i j ↔ complexRowPairing N i j ≠ 0 := by
  constructor
  · rintro ⟨s, hs, relation⟩
    unfold complexRowPairing
    have each (k : Fin q) : N i k * star (N j k) = s := by
      rw [relation k, mul_assoc, Unitary.mul_star_self_of_mem (B.entry_unit j k), mul_one]
    simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have positive : q ≠ 0 := (Nat.zero_lt_of_lt j.isLt).ne'
    exact mul_ne_zero (by exact_mod_cast positive) hs
  · intro pairing
    apply B.proportional_of_same_row i j
    by_contra different
    exact pairing (B.pairing_of_distinct_rows i j different)

end HadamardBlowup
end SymPlGH.TwoSorted
