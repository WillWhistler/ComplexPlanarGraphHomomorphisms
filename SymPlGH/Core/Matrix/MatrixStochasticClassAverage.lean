module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Class averaging from an idempotent stochastic Gram matrix

The positive support of a symmetric stochastic projection is a
partition. Each supported column is harmonic on its class, so the
finite maximum principle makes it constant there. A positive diagonal
forces the original matrix to have the same support as its Gram
projection and hence the same class-averaging table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Matrix
open scoped Matrix BigOperators

variable {I : Type*} [Fintype I]

/-- The members of the equivalence class of an index. -/
def matrixAverageClass (classes : Setoid I) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter (classes.r i)

/-- An index lies in the averaging class of `i` exactly when it is related to `i`. -/
theorem mem_matrixAverageClass (classes : Setoid I) {i j : I} :
    j ∈ matrixAverageClass classes i ↔ classes.r i j := by
  classical
  simp [matrixAverageClass]

/-- Replace every coordinate by the ordinary arithmetic mean on its
equivalence class. -/
def matrixClassAverage (classes : Setoid I) : Matrix I I ℝ := by
  classical
  exact fun i j => if classes.r i j then ((matrixAverageClass classes i).card : ℝ)⁻¹ else 0

private theorem positive_mul_entry_of_positive_term (A B : Matrix I I ℝ)
    (nonnegA : ∀ i j, 0 ≤ A i j) (nonnegB : ∀ i j, 0 ≤ B i j)
    {i j k : I} (ha : 0 < A i j) (hb : 0 < B j k) :
    0 < (A * B) i k := by
  classical
  rw [Matrix.mul_apply]
  exact (mul_pos ha hb).trans_le
    (Finset.single_le_sum (fun x _ => mul_nonneg (nonnegA i x) (nonnegB x k))
      (Finset.mem_univ j))

private theorem column_constant_of_positive_support (C : Matrix I I ℝ)
    (nonneg : ∀ i j, 0 ≤ C i j) (rowSum : ∀ i, ∑ j, C i j = 1)
    (positiveDiagonal : ∀ i, 0 < C i i) (idempotent : C * C = C)
    (transitive : ∀ {i j k}, 0 < C i j → 0 < C j k → 0 < C i k)
    {i j : I} (sameClass : 0 < C i j) (symmetric : ∀ x y, C x y = C y x) :
    C i j = C j j := by
  classical
  obtain ⟨m, _, maximal⟩ := Finset.exists_max_image
    (Finset.univ : Finset I) (fun k => C k j) ⟨j, Finset.mem_univ j⟩
  have harmonic : (∑ k : I, C m k * C k j) = C m j := by
    simpa only [Matrix.mul_apply] using congrArg (fun M : Matrix I I ℝ => M m j) idempotent
  have sumDifference : (∑ k : I, C m k * (C m j - C k j)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, rowSum, one_mul, harmonic, sub_self]
  have termZero (k : I) : C m k * (C m j - C k j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (nonneg m k) (sub_nonneg.mpr (maximal k hk)))).mp
        sumDifference k (Finset.mem_univ k)
  have atMax (k : I) (connected : 0 < C m k) : C m j = C k j :=
    sub_eq_zero.mp ((mul_eq_zero.mp (termZero k)).resolve_left connected.ne')
  have mj : 0 < C m j := (positiveDiagonal j).trans_le (maximal j (Finset.mem_univ j))
  have ji : 0 < C j i := by rwa [symmetric j i]
  exact (atMax i (transitive mj ji)).symm.trans (atMax j mj)

private theorem mul_gram_eq_of_gram_idempotent [DecidableEq I] (P : Matrix I I ℝ)
    (idempotent : (Pᵀ * P) * (Pᵀ * P) = Pᵀ * P) : P * (Pᵀ * P) = P := by
  let D : Matrix I I ℝ := 1 - Pᵀ * P
  have killed : (Pᵀ * P) * D = 0 := by
    dsimp only [D]
    rw [Matrix.mul_sub, Matrix.mul_one, idempotent, sub_self]
  have squareZero : (P * D)ᴴ * (P * D) = 0 := by
    calc
      _ = Dᴴ * ((Pᵀ * P) * D) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial P]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [killed, Matrix.mul_zero]
  have zero := Matrix.conjTranspose_mul_self_eq_zero.mp squareZero
  simp only [D, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at zero
  exact zero.symm

/-- A doubly stochastic real matrix with positive diagonal and an
idempotent Gram matrix is the averaging projection of its Gram
support partition. -/
theorem exists_classAverage_of_stochastic_gram_idempotent [DecidableEq I]
    (P : Matrix I I ℝ) (stochastic : P ∈ doublyStochastic ℝ I)
    (positiveDiagonal : ∀ i, 0 < P i i)
    (idempotent : (Pᵀ * P) * (Pᵀ * P) = Pᵀ * P) :
    Pᵀ * P = P ∧
      ∃ classes : Setoid I, (∀ i j, classes.r i j ↔ 0 < (Pᵀ * P) i j) ∧
        P = matrixClassAverage classes := by
  classical
  let C := Pᵀ * P
  have Cstochastic : C ∈ doublyStochastic ℝ I :=
    mul_mem (transpose_mem_doublyStochastic_iff.mpr stochastic) stochastic
  have Cnonneg (i j : I) : 0 ≤ C i j := nonneg_of_mem_doublyStochastic Cstochastic
  have Pnonneg (i j : I) : 0 ≤ P i j := nonneg_of_mem_doublyStochastic stochastic
  have Csymm (i j : I) : C i j = C j i := by
    simp only [C, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have intoGram {i j : I} (pos : 0 < P i j) : 0 < C i j :=
    positive_mul_entry_of_positive_term Pᵀ P (fun a b => Pnonneg b a) Pnonneg (positiveDiagonal i) pos
  have Cdiag (i : I) : 0 < C i i := intoGram (positiveDiagonal i)
  have Cidempotent : C * C = C := idempotent
  have Ctransitive {i j k : I} (hij : 0 < C i j) (hjk : 0 < C j k) : 0 < C i k := by
    rw [← Cidempotent]
    exact positive_mul_entry_of_positive_term C C Cnonneg Cnonneg hij hjk
  let classes : Setoid I :=
    { r := fun i j => 0 < C i j
      iseqv :=
        { refl := Cdiag
          symm := fun {i j} h => (Csymm j i).symm ▸ h
          trans := Ctransitive } }
  have column (i j : I) (pos : 0 < C i j) : C i j = C j j :=
    column_constant_of_positive_support C Cnonneg (sum_row_of_mem_doublyStochastic Cstochastic)
      Cdiag Cidempotent Ctransitive pos Csymm
  have row (i j : I) (pos : 0 < C i j) : C i j = C i i := by
    rw [Csymm i j]
    exact column j i (by rwa [Csymm j i])
  have rowsEqual (i k : I) (same : 0 < C i k) (j : I) : C k j = C i j := by
    by_cases support : 0 < C i j
    · have connected : 0 < C k j := Ctransitive (by rwa [Csymm k i]) support
      rw [column k j connected, column i j support]
    · have outside : ¬ 0 < C k j := fun hit => support (Ctransitive same hit)
      rw [le_antisymm (le_of_not_gt outside) (Cnonneg k j),
        le_antisymm (le_of_not_gt support) (Cnonneg i j)]
  have Pgram : P * C = P := mul_gram_eq_of_gram_idempotent P idempotent
  have equal : P = C := by
    ext i j
    calc
      _ = (P * C) i j := congrArg (fun M : Matrix I I ℝ => M i j) Pgram.symm
      _ = ∑ k : I, P i k * C i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        by_cases support : 0 < C i k
        · rw [rowsEqual i k support j]
        · have zero : P i k = 0 :=
            le_antisymm (le_of_not_gt (fun hit => support (intoGram hit))) (Pnonneg i k)
          rw [zero, zero_mul, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic stochastic, one_mul]
  refine ⟨equal.symm, classes, fun _ _ => Iff.rfl, equal.trans ?_⟩
  ext i j
  have rowMass : (∑ k ∈ matrixAverageClass classes i, C i i) = 1 := by
    rw [matrixAverageClass, Finset.sum_filter, ← sum_row_of_mem_doublyStochastic Cstochastic i]
    apply Finset.sum_congr rfl
    intro k _
    by_cases support : classes.r i k
    · rw [ite_eq_left support]
      exact (row i k support).symm
    · rw [ite_eq_right support]
      exact (le_antisymm (le_of_not_gt support) (Cnonneg i k)).symm
  have sizeNonzero : ((matrixAverageClass classes i).card : ℝ) ≠ 0 := by
    have pos := Finset.card_pos.mpr
      ⟨i, (mem_matrixAverageClass classes).mpr (classes.refl i)⟩
    exact Nat.cast_ne_zero.mpr pos.ne'
  have value : C i i = ((matrixAverageClass classes i).card : ℝ)⁻¹ := by
    have mass : ((matrixAverageClass classes i).card : ℝ) * C i i = 1 := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using rowMass
    have division := (eq_div_iff sizeNonzero).mpr ((mul_comm _ _).trans mass)
    simpa only [one_div] using division
  unfold matrixClassAverage
  by_cases support : classes.r i j
  · rw [ite_eq_left support]
    exact (row i j support).trans value
  · rw [ite_eq_right support]
    exact le_antisymm (le_of_not_gt support) (Cnonneg i j)

end SymPlGH.Core
