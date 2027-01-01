module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Lagrange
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
public import Mathlib.Algebra.MvPolynomial.CommRing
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
public import Mathlib.RingTheory.Polynomial.Pochhammer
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
# Spectral projections of a Hermitian matrix as polynomials

Used for Lemma 43.1 (ranges of projections, spectral
calculus in a matrix algebra closed under adjoints). A Hermitian matrix is
the sum `∑ μ • E μ` of orthogonal self-adjoint idempotents, each a polynomial
in the matrix (`exists_spectralProjections`); the polynomials are the Lagrange
basis polynomials of the distinct eigenvalues.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open Polynomial Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A polynomial of a diagonal matrix is the diagonal of the values. -/
theorem aeval_diagonal_eq (d : ι → ℂ) (q : ℂ[X]) :
    aeval (diagonal d) q = diagonal (fun i => q.eval (d i)) := by
  have h := aeval_algHom_apply (Matrix.diagonalAlgHom ℂ : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ) d q
  rw [Matrix.diagonalAlgHom_apply] at h
  rw [h, Matrix.diagonalAlgHom_apply]
  congr 1
  funext i
  have h' := aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : ι => ℂ) i) d q
  simp only [Pi.evalAlgHom_apply] at h'
  rw [← h', coe_aeval_eq_eval]

/-- **Spectral projections.** A Hermitian matrix is a combination of
orthogonal self-adjoint idempotents that are polynomials in it. -/
theorem exists_spectralProjections (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ∃ (Λ : Finset ℂ) (E : ℂ → Matrix ι ι ℂ),
      (∀ μ, ∃ q : ℂ[X], E μ = aeval A q) ∧
      (∀ μ ∈ Λ, ∀ ν ∈ Λ, E μ * E ν = if μ = ν then E μ else 0) ∧
      (∀ μ ∈ Λ, (E μ)ᴴ = E μ) ∧
      A = ∑ μ ∈ Λ, μ • E μ := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
  let d : ι → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  have hAφ : A = φ (diagonal d) := hA.spectral_theorem
  let Λ : Finset ℂ := Finset.univ.image d
  have mem (i : ι) : d i ∈ Λ := Finset.mem_image_of_mem d (Finset.mem_univ i)
  let L (μ : ℂ) : ℂ[X] := Lagrange.basis Λ id μ
  have evalL (μ : ℂ) (hμ : μ ∈ Λ) (i : ι) : (L μ).eval (d i) = if d i = μ then 1 else 0 := by
    by_cases h : d i = μ
    · subst h
      simpa using Lagrange.eval_basis_self (v := id) (Set.injOn_id _) (mem i)
    · simpa [h] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) (mem i)
  have aevalA (q : ℂ[X]) : aeval A q = φ (diagonal fun i => q.eval (d i)) := by
    rw [hAφ, aeval_algHom_apply, aeval_diagonal_eq]
  let E (μ : ℂ) : Matrix ι ι ℂ := aeval A (L μ)
  have hE (μ : ℂ) (hμ : μ ∈ Λ) : E μ = φ (diagonal fun i => if d i = μ then 1 else 0) := by
    simp only [E, aevalA, evalL μ hμ]
  refine ⟨Λ, E, fun μ => ⟨L μ, rfl⟩, ?_, ?_, ?_⟩
  · intro μ hμ ν hν
    rw [hE μ hμ, hE ν hν, ← map_mul, diagonal_mul_diagonal]
    by_cases h : μ = ν
    · subst h
      simp only [↓reduceIte]
      congr 2
      funext i
      split_ifs <;> simp
    · simp only [h, ↓reduceIte]
      have : (diagonal fun i => (if d i = μ then (1 : ℂ) else 0) * if d i = ν then 1 else 0) = 0 := by
        rw [← diagonal_zero]
        congr 1
        funext i
        by_cases h₁ : d i = μ
        · have h₂ : ¬ d i = ν := fun e => h (h₁.symm.trans e)
          simp [h₁, h₂, h]
        · simp [h₁]
      rw [this, map_zero]
  · intro μ hμ
    rw [hE μ hμ, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 2
    funext i
    by_cases h : d i = μ <;> simp [h]
  · conv_lhs => rw [hAφ]
    rw [Finset.sum_congr rfl fun μ hμ => (congrArg (fun M => μ • M) (hE μ hμ))]
    simp only [← map_smul, ← map_sum]
    congr 1
    ext i j
    simp only [diagonal_apply, Matrix.sum_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Λ (d i) (fun μ => μ)]
      simp [mem i]
    · simp [hij]

end SymPlGH.Decision.Spaces
