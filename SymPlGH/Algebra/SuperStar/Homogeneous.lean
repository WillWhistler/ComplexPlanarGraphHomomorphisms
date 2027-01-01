module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
public import SymPlGH.Algebra.Super.Sign
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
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
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# A homogeneous orthonormal basis of a super Hilbert space

A parity `γ` (a self-adjoint involution) of `ℂ^D` is diagonal, with entries `±1`, in an
orthonormal basis: `γ V = V diag((-1)^{par})` for a unitary `V` (the spectral theorem).

* `exists_homogeneousBasis`, with the sign `sgn e = (-1)^e` of `SymPlGH.Algebra.Super.Sign`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open SymPlGH.Algebra.Super (sgn)

/-- **A homogeneous orthonormal basis.** -/
theorem exists_homogeneousBasis {D : ℕ} (γ : Matrix (Fin D) (Fin D) ℂ) (h1 : γ * γ = 1)
    (h2 : γᴴ = γ) :
    ∃ (V : Matrix (Fin D) (Fin D) ℂ) (par : Fin D → ZMod 2), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      γ * V = V * diagonal (fun i => sgn (par i)) := by
  have hA : γ.IsHermitian := h2
  let V : Matrix (Fin D) (Fin D) ℂ := hA.eigenvectorUnitary
  have iso : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have coiso : V * Vᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  let lam : Fin D → ℂ := fun j => (hA.eigenvalues j : ℂ)
  have eig : γ * V = V * diagonal lam := by
    ext i j
    rw [mul_diagonal]
    have := congrFun (hA.mulVec_eigenvectorBasis j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at this
    simp only [Matrix.mul_apply, V, IsHermitian.eigenvectorUnitary_apply, lam]
    rw [this, mul_comm]
  have sq : diagonal lam * diagonal lam = 1 := by
    have e : diagonal lam = Vᴴ * γ * V := by
      rw [Matrix.mul_assoc, eig, ← Matrix.mul_assoc, iso, Matrix.one_mul]
    rw [e]
    calc Vᴴ * γ * V * (Vᴴ * γ * V) = Vᴴ * γ * (V * Vᴴ) * γ * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [coiso, Matrix.mul_one, Matrix.mul_assoc Vᴴ γ γ, h1, Matrix.mul_one, iso]
  have lam2 (j : Fin D) : lam j * lam j = 1 := by
    have := congrFun (congrFun sq j) j
    simpa [diagonal_mul_diagonal] using this
  refine ⟨V, fun j => if lam j = 1 then 0 else 1, iso, coiso, ?_⟩
  rw [eig]
  congr 2
  funext j
  by_cases h : lam j = 1
  · simp [sgn, h]
  · have : lam j = -1 := by
      have : (lam j - 1) * (lam j + 1) = 0 := by linear_combination lam2 j
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd (sub_eq_zero.mp h') h
      · exact eq_neg_of_add_eq_zero_left h'
    simp [sgn, this]

end SymPlGH.Algebra.SuperStar
