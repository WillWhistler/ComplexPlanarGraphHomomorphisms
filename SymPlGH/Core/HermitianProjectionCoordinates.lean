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
# Orthonormal coordinates for a Hermitian projection

The range of a Hermitian idempotent admits orthonormal
coordinates whose inclusion has this idempotent as its
range projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Module

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem matrix_of_isometry {d : ℕ}
    (incl : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ X)
    (P : Matrix X X ℂ)
    (adjProd : incl.toLinearMap ∘ₗ incl.toLinearMap.adjoint = P.toEuclideanLin) :
    ∃ E : Matrix X (Fin d) ℂ, Eᴴ * E = 1 ∧ E * Eᴴ = P := by
  let a := incl.toLinearMap
  let E := (Matrix.toEuclideanLin).symm a
  have unit : a.adjoint ∘ₗ a = LinearMap.id := incl.adjoint_comp_self'
  have read : E.toEuclideanLin = a := LinearEquiv.apply_symm_apply _ _
  have readAdj : (Eᴴ).toEuclideanLin = a.adjoint := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, read]
  refine ⟨E, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    calc
      (Eᴴ * E).toEuclideanLin = (Eᴴ).toEuclideanLin ∘ₗ E.toEuclideanLin :=
        Matrix.toLpLin_mul_same 2 Eᴴ E
      _ = LinearMap.id := (congrArg₂ LinearMap.comp readAdj read).trans unit
      _ = _ := (Matrix.toLpLin_one 2).symm
  · apply Matrix.toEuclideanLin.injective
    calc
      (E * Eᴴ).toEuclideanLin = E.toEuclideanLin ∘ₗ (Eᴴ).toEuclideanLin :=
        Matrix.toLpLin_mul_same 2 E Eᴴ
      _ = a ∘ₗ a.adjoint := congrArg₂ LinearMap.comp read readAdj
      _ = P.toEuclideanLin := adjProd

/-- A Hermitian idempotent is the range projection of an
isometric inclusion with finitely many orthonormal columns. -/
theorem hermitianProjection_coordinates (P : Matrix X X ℂ)
    (idem : P * P = P) (adj : Pᴴ = P) :
    ∃ (d : ℕ) (E : Matrix X (Fin d) ℂ), Eᴴ * E = 1 ∧ E * Eᴴ = P := by
  let f := P.toEuclideanLin
  have hp : f.IsSymmetricProjection := by
    refine ⟨?_, (LinearMap.isSymmetric_iff_isSelfAdjoint f).mpr ?_⟩
    · change f ∘ₗ f = f
      rw [← Matrix.toLpLin_mul_same]
      exact congrArg Matrix.toEuclideanLin idem
    · change f.adjoint = f
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, adj]
  let V := LinearMap.range f
  let c := (stdOrthonormalBasis ℂ V).repr.symm
  let incl := V.subtypeₗᵢ.comp c.toLinearIsometry
  let a := incl.toLinearMap
  have unit : a.adjoint ∘ₗ a = LinearMap.id := incl.adjoint_comp_self'
  have inRange : LinearMap.range a = V := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (c y).prop
    · intro hx
      refine ⟨c.symm ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (c.apply_symm_apply ⟨x, hx⟩)
  let g := a ∘ₗ a.adjoint
  have hg : g.IsSymmetricProjection := by
    refine ⟨?_, LinearMap.isSymmetric_self_comp_adjoint a⟩
    change (a ∘ₗ a.adjoint) ∘ₗ (a ∘ₗ a.adjoint) = a ∘ₗ a.adjoint
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc a.adjoint, unit, LinearMap.id_comp]
  have gRange : LinearMap.range g = V := by
    have range := LinearMap.range_adjoint_comp_self a.adjoint
    rw [LinearMap.adjoint_adjoint] at range
    exact range.trans inRange
  exact ⟨finrank ℂ V, matrix_of_isometry incl P (hg.ext hp gRange)⟩

end SymPlGH.CopyPartition
