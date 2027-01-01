module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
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
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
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
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Bilinear
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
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
# Exact rank factorization of a finite idempotent matrix

An idempotent `E` is projection onto its range. Choosing a basis of
that range gives rectangular matrices `A`, `B` with `E=A*B` and
`B*A=1`. The intermediate index has exactly `rank E` elements. This
factorization supports a finite-label proof of the weighted permutation
cycle sum, and proves the integer trace value without a characteristic
zero assumption.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical

variable {K D : Type*} [Field K] [Fintype D]

/-- The range-basis factorization of an idempotent matrix. -/
theorem matrixIdempotent_rank_factorization
    (E : Matrix D D K) (hidem : E * E = E) :
    ∃ (A : Matrix D (Fin E.rank) K)
      (B : Matrix (Fin E.rank) D K),
      A * B = E ∧ B * A = 1 := by
  classical
  let L := E.toLin'
  let S := LinearMap.range L
  let inclusion : S →ₗ[K] (D → K) :=
    Submodule.subtype S
  let projection : (D → K) →ₗ[K] S :=
    L.rangeRestrict
  have hLL : L ∘ₗ L = L := by
    change E.toLin' ∘ₗ E.toLin' = E.toLin'
    rw [← Matrix.toLin'_mul, hidem]
  have hIP : inclusion ∘ₗ projection = L := by
    ext vector
    rfl
  have hPI : projection ∘ₗ inclusion = LinearMap.id := by
    apply LinearMap.ext
    intro vector
    apply Subtype.ext
    change L vector.1 = vector.1
    obtain ⟨preimage, hpreimage⟩ := vector.property
    rw [← hpreimage]
    exact LinearMap.congr_fun hLL preimage
  have hrank : Module.finrank K S = E.rank := by
    change Module.finrank K (LinearMap.range E.toLin') =
      E.rank
    have hmatrixRank : E.rank =
        Module.finrank K
          (LinearMap.range E.toLin') := by
      rw [← Matrix.toLin_eq_toLin']
      exact Matrix.rank_eq_finrank_range_toLin E
        (Pi.basisFun K D) (Pi.basisFun K D)
    exact hmatrixRank.symm
  let basisS := Module.finBasisOfFinrankEq K S hrank
  let basisD := Pi.basisFun K D
  let A : Matrix D (Fin E.rank) K :=
    (LinearMap.toMatrix basisS basisD) inclusion
  let B : Matrix (Fin E.rank) D K :=
    (LinearMap.toMatrix basisD basisS) projection
  refine ⟨A, B, ?_, ?_⟩
  · calc
      A * B = (LinearMap.toMatrix basisD basisD)
          (inclusion ∘ₗ projection) := by
        exact (LinearMap.toMatrix_comp basisD basisS
          basisD inclusion projection).symm
      _ = E := by
        rw [hIP]
        change (LinearMap.toMatrix basisD basisD)
          E.toLin' = E
        rw [← Matrix.toLin_eq_toLin']
        exact LinearMap.toMatrix_toLin basisD basisD E
  · calc
      B * A = (LinearMap.toMatrix basisS basisS)
          (projection ∘ₗ inclusion) := by
        exact (LinearMap.toMatrix_comp basisS basisD
          basisS projection inclusion).symm
      _ = 1 := by rw [hPI, LinearMap.toMatrix_id]

/-- The trace of an idempotent matrix is its rank as a scalar. -/
theorem matrixIdempotent_trace_eq_rank
    (E : Matrix D D K) (hidem : E * E = E) :
    Matrix.trace E = (E.rank : K) := by
  classical
  obtain ⟨A, B, hAB, hBA⟩ :=
    matrixIdempotent_rank_factorization E hidem
  calc
    Matrix.trace E = Matrix.trace (A * B) := by
      rw [hAB]
    _ = Matrix.trace (B * A) :=
      Matrix.trace_mul_comm A B
    _ = Matrix.trace
        (1 : Matrix (Fin E.rank) (Fin E.rank) K) := by
      rw [hBA]
    _ = (E.rank : K) := by simp

end SymPlGH.Core
