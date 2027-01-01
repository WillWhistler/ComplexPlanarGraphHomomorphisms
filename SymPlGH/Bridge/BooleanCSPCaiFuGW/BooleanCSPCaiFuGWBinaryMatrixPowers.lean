module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Tactic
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Two-scalar computation of binary transition powers

Cayley–Hamilton expresses each power as a linear combination of the
identity and one fixed matrix. The scalar formulas include repeated
and zero characteristic roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {K : Type*} [Field K]

private theorem binaryMatrixPower_mul_sub (M : Matrix (Fin 2) (Fin 2) K) {α β : K}
    (trace : M.trace = α + β) (det : M.det = α * β) :
    M * (M - β • 1) = α • (M - β • 1) := by
  have characteristic := M.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at characteristic
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at characteristic
  have square : M ^ 2 = M.trace • M - M.det • 1 := by
    rw [← sub_eq_zero]
    calc
      _ = M ^ 2 - M.trace • M + M.det • 1 := by abel
      _ = 0 := characteristic
  rw [mul_sub, mul_smul_comm, mul_one, ← pow_two, square, trace, det, add_smul, smul_sub, smul_smul]
  abel

private theorem binaryMatrixPower_eq_of_recurrence (M : Matrix (Fin 2) (Fin 2) K)
    {α β : K} (trace : M.trace = α + β) (det : M.det = α * β)
    (r : ℕ → K) (zero : r 0 = 0) (succ : ∀ n, r (n + 1) = β ^ n + α * r n)
    (n : ℕ) :
    M ^ n = β ^ n • 1 + r n • (M - β • 1) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [pow_succ', ih, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
      binaryMatrixPower_mul_sub M trace det, smul_smul, succ, pow_succ, add_smul]
    have expand : β ^ n • M = (β ^ n * β) • (1 : Matrix (Fin 2) (Fin 2) K) +
        β ^ n • (M - β • 1) := by
      rw [smul_sub, smul_smul]
      abel
    rw [expand, mul_comm (r n) α]
    abel

/-- The divided difference of the two powers is the second scalar in
the binary matrix power, with the confluent formula at equal roots. -/
noncomputable def binaryMatrixPowerCoefficient (α β : K) (n : ℕ) : K := by
  classical
  exact if α = β then (n : K) * β ^ (n - 1) else (α ^ n - β ^ n) / (α - β)

private theorem binaryMatrixPowerCoefficient_zero (α β : K) :
    binaryMatrixPowerCoefficient α β 0 = 0 := by
  classical
  simp [binaryMatrixPowerCoefficient]

private theorem binaryMatrixPowerCoefficient_succ (α β : K) (n : ℕ) :
    binaryMatrixPowerCoefficient α β (n + 1) =
      β ^ n + α * binaryMatrixPowerCoefficient α β n := by
  classical
  by_cases equal : α = β
  · subst α
    cases n with
    | zero => simp [binaryMatrixPowerCoefficient]
    | succ k =>
        simp [binaryMatrixPowerCoefficient, pow_succ]
        ring
  · rw [binaryMatrixPowerCoefficient, ite_eq_right equal, binaryMatrixPowerCoefficient, ite_eq_right equal]
    have difference : α - β ≠ 0 := sub_ne_zero.mpr equal
    field_simp
    ring

/-- Compute all entries of a binary matrix power from the same two
scalars and the fixed matrix `M - βI`. -/
theorem binaryMatrixPower_eq_twoScalars (M : Matrix (Fin 2) (Fin 2) K)
    {α β : K} (trace : M.trace = α + β) (det : M.det = α * β) (n : ℕ) :
    M ^ n = β ^ n • 1 + binaryMatrixPowerCoefficient α β n • (M - β • 1) :=
  binaryMatrixPower_eq_of_recurrence M trace det (binaryMatrixPowerCoefficient α β)
    (binaryMatrixPowerCoefficient_zero α β) (binaryMatrixPowerCoefficient_succ α β) n

end SymPlGH.Bridge
