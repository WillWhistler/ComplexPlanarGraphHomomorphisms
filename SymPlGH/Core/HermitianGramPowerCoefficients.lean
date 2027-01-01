module

public import Mathlib.Analysis.Matrix.PosDef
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
# Spectral coefficients of a Gram path

The power expansion keeps one spectral term per orthonormal
eigenvector. In a Gram path the zero eigenvalue terms vanish
even at exponent zero, because their left projections kill
the rectangular matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical BigOperators Matrix ComplexOrder

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R]

/-- The spectral projection of a Hermitian matrix onto its `i`-th eigenvector. -/
def hermitianSpectralLine {G : Matrix L L ℂ} (hG : G.IsHermitian) (i : L) : Matrix L L ℂ :=
  (Unitary.conjStarAlgAut ℂ (Matrix L L ℂ) hG.eigenvectorUnitary)
    (Matrix.diagonal (Pi.single i 1))

private theorem diagonal_eq_sum_spectralLines (v : L → ℂ) :
    Matrix.diagonal v = ∑ i : L, v i • Matrix.diagonal (Pi.single i 1) := by
  ext x y
  by_cases equal : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pi.single_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [Matrix.diagonal_apply_ne _ equal, Matrix.sum_apply, Matrix.smul_apply, smul_zero,
      Finset.sum_const_zero]

/-- A power of a Hermitian matrix as a sum over its spectral lines. -/
theorem hermitian_power_eq_sum_spectralLines {G : Matrix L L ℂ} (hG : G.IsHermitian) (n : ℕ) :
    G ^ n = ∑ i : L, ((hG.eigenvalues i : ℂ)^n) • hermitianSpectralLine hG i := by
  let U := Unitary.conjStarAlgAut ℂ (Matrix L L ℂ) hG.eigenvectorUnitary
  have diagonalize : G = U (Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ))) := hG.spectral_theorem
  calc
    G ^ n = U ((Matrix.diagonal (fun i => (hG.eigenvalues i : ℂ))) ^ n) := by
      rw [map_pow, ← diagonalize]
    _ = _ := by
      rw [Matrix.diagonal_pow, diagonal_eq_sum_spectralLines, map_sum]
      simp only [U, map_smul, hermitianSpectralLine, Pi.pow_apply]

omit [Fintype R] in
/-- A power of a Hermitian matrix times a matrix as a sum over spectral lines. -/
theorem hermitian_power_mul_eq_sum_spectralLines {G : Matrix L L ℂ} (hG : G.IsHermitian)
    (A : Matrix L R ℂ) (n : ℕ) :
    G ^ n * A = ∑ i : L, ((hG.eigenvalues i : ℂ)^n) • (hermitianSpectralLine hG i * A) := by
  rw [hermitian_power_eq_sum_spectralLines hG n, Matrix.sum_mul]
  simp only [Matrix.smul_mul]

/-- If `G` is a nonzero multiple of `A * Aᴴ`, the spectral line of `G` at a zero eigenvalue
    annihilates `A`. -/
theorem hermitianSpectralLine_mul_eq_zero_of_gram
    {G : Matrix L L ℂ} (hG : G.IsHermitian)
    (A : Matrix L R ℂ) (scale : ℂ) (live : scale ≠ 0) (gram : G = scale • (A * Aᴴ))
    (i : L) (zero : hG.eigenvalues i = 0) : hermitianSpectralLine hG i * A = 0 := by
  let U := Unitary.conjStarAlgAut ℂ (Matrix L L ℂ) hG.eigenvectorUnitary
  let P : Matrix L L ℂ := Matrix.diagonal (Pi.single i 1)
  let E : Matrix L L ℂ := Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ))
  have killed : P * E = 0 := by
    rw [show P = Matrix.diagonal (Pi.single i 1) from rfl,
      show E = Matrix.diagonal (fun j => (hG.eigenvalues j : ℂ)) from rfl,
      Matrix.diagonal_mul_diagonal]
    ext x y
    by_cases equal : x = y
    · subst y
      by_cases eq : x = i
      · subst x
        simp [zero]
      · simp [Pi.single_eq_of_ne eq]
    · simp [Matrix.diagonal_apply_ne _ equal]
  have diagonalize : G = U E := hG.spectral_theorem
  have left : hermitianSpectralLine hG i * G = 0 := by
    change U P * G = 0
    rw [diagonalize, ← map_mul, killed, map_zero]
  have scaled := (congrArg (fun X => hermitianSpectralLine hG i * X) gram).symm.trans left
  rw [Matrix.mul_smul] at scaled
  exact (Matrix.mul_self_mul_conjTranspose_eq_zero A (hermitianSpectralLine hG i)).mp
    ((smul_eq_zero.mp scaled).resolve_left live)

end SymPlGH
