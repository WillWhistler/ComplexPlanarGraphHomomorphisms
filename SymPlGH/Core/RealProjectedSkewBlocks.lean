module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Real skew matrices in symmetric projector coordinates

A real symmetric commutator that commutes with its symmetric
factor has zero squared trace. This reduces skew elements in
a matrix space with commuting symmetric part to its orthogonal
symmetric projection blocks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical BigOperators Matrix

variable {X H : Type} [Fintype X] [Fintype H]

private theorem matrix_eq_zero_of_trace_transpose_mul_eq_zero
    (A : Matrix X X ℝ) (zero : Matrix.trace (Aᵀ * A) = 0) : A = 0 := by
  change ∑ i, ∑ j, A j i * A j i = 0 at zero
  ext i j
  have each (i : X) : ∑ z, A z i * A z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg
      (fun z _ => mul_self_nonneg (A z x)))).mp zero i (Finset.mem_univ i)
  have product := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => mul_self_nonneg (A z j))).mp
    (each j) i (Finset.mem_univ i)
  exact (mul_self_eq_zero.mp product)

omit [Fintype H] in
/-- All real skew members commute with the symmetric members if
the matrix space is multiplicatively closed and its symmetric
members commute with each other. -/
theorem commute_skew_of_pairwise_commuting_symmetric
    (V : Submodule ℝ (Matrix X X ℝ))
    (mul : ∀ A ∈ V, ∀ B ∈ V, A * B ∈ V)
    (commuteSym : ∀ A ∈ V, ∀ B ∈ V, Aᵀ = A → Bᵀ = B → Commute A B)
    {S A : Matrix X X ℝ} (s : S ∈ V) (a : A ∈ V) (symmetric : Sᵀ = S) (skew : Aᵀ = -A) :
    Commute S A := by
  let C := S * A - A * S
  have inV : C ∈ V := V.sub_mem (mul _ s _ a) (mul _ a _ s)
  have symC : Cᵀ = C := by
    simp only [C, Matrix.transpose_sub, Matrix.transpose_mul, symmetric, skew, neg_mul, mul_neg]
    abel
  have commute := commuteSym _ inV _ s symC symmetric
  have trace : Matrix.trace (C * C) = 0 := by
    have expansion : Matrix.trace (C * C) =
        Matrix.trace (C * S * A) - Matrix.trace (C * A * S) := by
      conv_lhs => rw [show C * C = C * (S * A - A * S) from rfl]
      rw [mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc]
    rw [expansion, Matrix.trace_mul_cycle C A S, commute.eq, sub_self]
  have zero : C = 0 := matrix_eq_zero_of_trace_transpose_mul_eq_zero C
    (by rw [symC]; exact trace)
  exact sub_eq_zero.mp zero

/-- The square of a skew matrix determines its support inside a
finite orthogonal decomposition by symmetric projections. -/
theorem skew_eq_sum_of_orthogonalProjection_blocks
    (A : Matrix X X ℝ) (skew : Aᵀ = -A)
    (Q : H → Matrix X X ℝ)
    (projection : ∀ i j, Q i * Q j = if i = j then Q i else 0)
    (symmetric : ∀ i, (Q i)ᵀ = Q i)
    (commutes : ∀ i, Commute A (Q i))
    (coefficient : H → ℝ) (square : A * A = ∑ i, coefficient i • Q i) :
    A = ∑ i, A * Q i ∧
      (∀ i, (A * Q i)ᵀ = -(A * Q i)) ∧
      (∀ i, (A * Q i) * (A * Q i) = coefficient i • Q i) := by
  have reads (i j : H) : Q i * Q j = if i = j then Q i else 0 := projection i j
  let P := ∑ i, Q i
  have idem (i : H) : Q i * Q i = Q i := by rw [reads, ite_eq_left rfl]
  have readLeft (i : H) : Q i * P = Q i := by
    simp only [P, Finset.mul_sum, reads, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have stable : P * P = P := by
    change (∑ i, Q i) * P = P
    rw [Finset.sum_mul]
    simp only [readLeft, P]
  have comm : Commute A P := by
    simp only [P, Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (commutes i).eq)
  have symmetricP : Pᵀ = P := by
    simp only [P, Matrix.transpose_sum, symmetric]
  have squareRead (i : H) : (A * A) * Q i = coefficient i • Q i := by
    rw [square, Finset.sum_mul]
    simp only [Matrix.smul_mul, reads, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have squareOnP : (A * A) * P = A * A := by
    calc
      _ = ∑ i, (A * A) * Q i := by rw [show P = ∑ i, Q i from rfl, Finset.mul_sum]
      _ = ∑ i, coefficient i • Q i := Finset.sum_congr rfl (fun i _ => squareRead i)
      _ = _ := square.symm
  let C := A - A * P
  have Cskew : Cᵀ = -C := by
    simp only [C, Matrix.transpose_sub, Matrix.transpose_mul, skew, symmetricP,
      mul_neg, ← comm.eq]
    abel
  have Csquare : C * C = 0 := by
    have jig : A * P * A = A * A * P := by rw [mul_assoc, ← comm.eq, ← mul_assoc]
    have jig₂ : A * P * (A * P) = A * A * P := by
      rw [← mul_assoc, jig, mul_assoc, stable]
    have jig₃ : A * (A * P) = A * A := by rw [← mul_assoc, squareOnP]
    simp only [C, sub_mul, mul_sub, jig, jig₂, squareOnP, jig₃]
    abel
  have Czero : C = 0 := matrix_eq_zero_of_trace_transpose_mul_eq_zero C
    (by rw [Cskew, neg_mul, Csquare, neg_zero, Matrix.trace_zero])
  have supported : A = A * P := sub_eq_zero.mp Czero
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · exact supported.trans (by simp only [P, Finset.mul_sum])
  · rw [Matrix.transpose_mul, symmetric, skew, mul_neg, ← (commutes i).eq]
  · rw [← mul_assoc, mul_assoc A (Q i) A, ← (commutes i).eq,
      ← mul_assoc A A (Q i), mul_assoc (A * A), idem, squareRead]

end SymPlGH
