module

public import Mathlib.Analysis.Matrix.Spectrum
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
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
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Orthonormal bases of the range of a projection

Theorem 13.32, evaluating the columns: extension to sums and orthogonal ranges is
by block matrices and ordinary ranges. The range of a self-adjoint idempotent matrix `P` has an
orthonormal basis: an isometry `B` with `B* B = 1` and `B B* = P` (`exists_rangeBasis`), the
eigenvectors of eigenvalue one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open Matrix
open scoped Matrix

/-- **An orthonormal basis of the range of a self-adjoint idempotent.** -/
theorem exists_rangeBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ)
    (hs : Pᴴ = P) (hi : P * P = P) :
    ∃ (m : ℕ) (B : Matrix ι (Fin m) ℂ), Bᴴ * B = 1 ∧ B * Bᴴ = P := by
  have hP : P.IsHermitian := hs
  set U : Matrix ι ι ℂ := (hP.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set lam : ι → ℝ := hP.eigenvalues
  have hsp : P = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    have := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hD : diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => (lam i : ℂ)) =
      diagonal (fun i => (lam i : ℂ)) := by
    have e : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hi]
    rw [hsp] at e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
      ← Matrix.mul_assoc (Uᴴ * U), ← Matrix.mul_assoc _ Uᴴ U, Matrix.mul_one,
      Matrix.mul_assoc (diagonal _) Uᴴ U] using e
  have hlam : ∀ i, (lam i : ℂ) = 0 ∨ (lam i : ℂ) = 1 := by
    intro i
    have e := congrFun (congrFun hD i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at e
    have : (lam i : ℂ) * ((lam i : ℂ) - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  classical
  let S := {i : ι // (lam i : ℂ) = 1}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let B : Matrix ι (Fin (Fintype.card S)) ℂ := Matrix.of fun x k => U x (e k).1
  refine ⟨Fintype.card S, B, ?_, ?_⟩
  · ext k l
    have h := congrFun (congrFun hUU (e k).1) (e l).1
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply] at h ⊢
    rw [h]
    by_cases hkl : k = l
    · subst hkl; simp
    · have : (e k).1 ≠ (e l).1 := fun h' => hkl (e.injective (Subtype.ext h'))
      simp [hkl, this]
  · ext x y
    rw [hsp]
    simp only [B]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [e.sum_comp (fun s : S => U x s.1 * star (U y s.1))]
    have hsub : ∑ s : S, U x s.1 * star (U y s.1) =
        ∑ i ∈ Finset.univ.filter (fun i => (lam i : ℂ) = 1), U x i * star (U y i) :=
      (Finset.sum_subtype _ (fun i => by simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]) (fun i => U x i * star (U y i))).symm
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hlam i with h | h <;> simp [Matrix.diagonal_apply, h]

end SymPlGH.Tensor.Symmetry
