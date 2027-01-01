module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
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
# A partial isometry on the complement of its kernel

A linear map satisfying the partial isometry equation is unitary
from the orthogonal complement of its kernel onto its range.
The inverse is its adjoint on the range.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Restrict a partial isometry to its initial and final spaces. -/
def partialIsometryOnKernelComplement
    (A : E →ₗ[ℂ] F) (copyLaw : A ∘ₗ A.adjoint ∘ₗ A = A) :
    A.kerᗮ ≃ₗᵢ[ℂ] A.range := by
  have reflected : A.adjoint ∘ₗ A ∘ₗ A.adjoint = A.adjoint := by
    simpa only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.comp_assoc]
      using congrArg LinearMap.adjoint copyLaw
  have left (x : A.kerᗮ) : A.adjoint (A x) = x := by
    have mem : (x : E) ∈ A.adjoint.range := A.orthogonal_ker ▸ x.property
    obtain ⟨y, value⟩ := mem
    rw [← value]
    exact LinearMap.congr_fun reflected y
  have right (y : A.range) : A (A.adjoint y) = y := by
    obtain ⟨x, value⟩ := y.property
    rw [← value]
    exact LinearMap.congr_fun copyLaw x
  let forward : A.kerᗮ →ₗ[ℂ] A.range :=
    (A.comp A.kerᗮ.subtype).codRestrict A.range (fun x => ⟨x, rfl⟩)
  let inverse : A.range →ₗ[ℂ] A.kerᗮ :=
    (A.adjoint.comp A.range.subtype).codRestrict A.kerᗮ (fun y => A.orthogonal_ker.symm ▸ ⟨(y : F), rfl⟩)
  have forwardInverse : forward.comp inverse = LinearMap.id := by
    ext y
    exact right y
  have inverseForward : inverse.comp forward = LinearMap.id := by
    ext x
    exact left x
  let e : A.kerᗮ ≃ₗ[ℂ] A.range :=
    { __ := forward
      invFun := inverse
      left_inv := LinearMap.congr_fun inverseForward
      right_inv := LinearMap.congr_fun forwardInverse }
  refine ⟨e, ?_⟩
  intro x
  change ‖A x‖ = ‖(x : E)‖
  have product := LinearMap.adjoint_inner_right A (x : E) (A x)
  rw [left x] at product
  have square : ‖(x : E)‖ ^ 2 = ‖A x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), product]
  exact ((sq_eq_sq₀ (norm_nonneg (x : E)) (norm_nonneg (A x))).1 square).symm

/-- The partial isometry agrees with `A` on the kernel complement. -/
@[simp] theorem partialIsometryOnKernelComplement_apply
    (A : E →ₗ[ℂ] F) (copyLaw : A ∘ₗ A.adjoint ∘ₗ A = A) (x : A.kerᗮ) :
    (partialIsometryOnKernelComplement A copyLaw x : F) = A x := rfl

end SymPlGH.CopyPartition
