module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.LinearAlgebra.Matrix.Hermitian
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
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
public import Mathlib.LinearAlgebra.LinearPMap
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
# The constant vector on a diagonal Hadamard wheel

The two single-index sums of the squared three-star are the order of
the Hadamard table. The diagonal double-star and its adjoint therefore
both send the all-ones vector to the order times that vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HadamardWheel

open scoped BigOperators Kronecker Matrix

variable {K I J I' J' : Type*} [Field K]

/-- A unitary table obtained by dividing a Hadamard block by a
square root of its order. The shore types may be distinct. -/
structure IsNormalizedHadamard [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (conj : K →+* K) (scale : K) (U : Matrix I J K) : Prop where
  leftOrder : (Fintype.card I : K) = scale
  rightOrder : (Fintype.card J : K) = scale
  scaleNonzero : scale ≠ 0
  entryNormSq (i : I) (j : J) : U i j * conj (U i j) = scale⁻¹
  rowOrthogonality : U * (U.map conj)ᵀ = 1
  column_orthogonality : (U.map conj)ᵀ * U = 1

/-- The transpose of a normalized Hadamard matrix is normalized Hadamard. -/
theorem IsNormalizedHadamard.transpose
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {conj : K →+* K} {scale : K} {U : Matrix I J K}
    (h : IsNormalizedHadamard conj scale U) : IsNormalizedHadamard conj scale Uᵀ := by
  refine ⟨h.rightOrder, h.leftOrder, h.scaleNonzero, fun j i => h.entryNormSq i j, ?_, ?_⟩
  · change Uᵀ * U.map conj = 1
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
      using congrArg Matrix.transpose h.column_orthogonality
  · change U.map conj * Uᵀ = 1
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]
      using congrArg Matrix.transpose h.rowOrthogonality

/-- A scalar column Gram gives the same scale on the conjugate square sum. -/
theorem sum_mulVec_normSq_of_columnGram [Fintype I] [Fintype J] [DecidableEq J]
    (conj : K →+* K) (U : Matrix I J K) (scale : K)
    (column_orthogonality : (U.map conj)ᵀ * U = scale • 1) (v : J → K) :
    (∑ i, (U *ᵥ v) i * conj ((U *ᵥ v) i)) = scale * ∑ j, v j * conj (v j) := by
  have conjMulVec :
      (fun i => conj ((U *ᵥ v) i)) = (fun j => conj (v j)) ᵥ* (U.map conj)ᵀ := by
    funext i
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, map_mul,
      Matrix.transpose_apply, Matrix.map_apply, mul_comm]
  calc
    _ = (fun i => conj ((U *ᵥ v) i)) ⬝ᵥ (U *ᵥ v) := by simp only [dotProduct, mul_comm]
    _ = _ := by
      rw [conjMulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        column_orthogonality, Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul]
      simp only [dotProduct, mul_comm]

end SymPlGH.HadamardWheel
