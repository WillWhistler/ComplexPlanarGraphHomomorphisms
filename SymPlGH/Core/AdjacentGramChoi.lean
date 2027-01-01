module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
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
# Choi maps of adjacent reduced Grams

The Choi map reshuffles the two adjacent boundary indices of a Gram.
A Gram factor gives Kraus matrices. If the marginal Grams are
proportional to projections, the source is the transpose projection
and the target is the other marginal projection.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Choi coefficients as a linear operator in matrix-entry coordinates. -/
def adjacentChoiOperator {K : Type*} (R : Matrix (X × Y) (X × Y) K) :
    Matrix (Y × Y) (X × X) K :=
  Matrix.of fun p q => R (q.1,p.1) (q.2,p.2)

/-- Apply the Choi operator to a matrix in the original coordinates. -/
def applyAdjacentChoi {K : Type*} [Semiring K]
    (R : Matrix (X × Y) (X × Y) K) (A : Matrix X X K) : Matrix Y Y K :=
  Matrix.of fun y y' => (adjacentChoiOperator R *ᵥ fun p => A p.1 p.2) (y,y')

/-- The slices of a Gram factor become the Kraus matrices. -/
def adjacentKraus {K : Type*} (U : Matrix (X × Y) Z K) (z : Z) : Matrix Y X K :=
  Matrix.of fun y x => U (x,y) z

/-- Read the left Gram factor by combining the right index and the
summed index. -/
def adjacentLeftFactor {K : Type*} (U : Matrix (X × Y) Z K) : Matrix X (Y × Z) K :=
  Matrix.of fun x p => U (x,p.1) p.2

/-- Read the right Gram factor by combining the left index and the
summed index. -/
def adjacentRightFactor {K : Type*} (U : Matrix (X × Y) Z K) : Matrix Y (X × Z) K :=
  Matrix.of fun y p => U (p.1,y) p.2

omit [Fintype Y] in
/-- The Schur contraction of a Gram reshuffle is its Kraus sum. -/
theorem applyAdjacentChoi_gram_eq_kraus_sum
    (U : Matrix (X × Y) Z ℂ) (A : Matrix X X ℂ) :
    applyAdjacentChoi (U * Uᴴ) A =
      ∑ z, (adjacentKraus U z) * (A * (adjacentKraus U z)ᴴ) := by
  ext y y'
  simp only [applyAdjacentChoi, adjacentChoiOperator, adjacentKraus, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply]
  calc
    _ = ∑ x : X, ∑ z : Z, ∑ x' : X,
        (U (x,y) z * star (U (x',y') z)) * A x x' := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = ∑ z : Z, ∑ x : X, ∑ x' : X,
        (U (x,y) z * star (U (x',y') z)) * A x x' := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro x' _
      ring

private theorem idempotent_mul_gramFactor
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (U : Matrix A B ℂ) (P : Matrix A A ℂ)
    (projector : IsIdempotentElem P) (scalar : ℂ)
    (gram : U * Uᴴ = scalar • P) :
    P * U = U := by
  have zero : (1 - P) * (U * Uᴴ) = 0 := by
    rw [gram, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, projector.eq, sub_self, smul_zero]
  have h := (Matrix.mul_self_mul_conjTranspose_eq_zero U (1 - P)).mp zero
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact h.symm

/-- The Kraus slices land in the target projection and vanish
outside the transposed source projection. -/
theorem adjacentKraus_marginal_support
    [DecidableEq X] [DecidableEq Y]
    (U : Matrix (X × Y) Z ℂ) (P : Matrix X X ℂ) (Q : Matrix Y Y ℂ)
    (ip : IsIdempotentElem P) (iq : IsIdempotentElem Q) (a b : ℂ)
    (left : adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ = a • P)
    (right : adjacentRightFactor U * (adjacentRightFactor U)ᴴ = b • Q)
    (z : Z) :
    adjacentKraus U z * Pᵀ = adjacentKraus U z ∧
      Q * adjacentKraus U z = adjacentKraus U z := by
  have lp := idempotent_mul_gramFactor (adjacentLeftFactor U) P ip a left
  have rp := idempotent_mul_gramFactor (adjacentRightFactor U) Q iq b right
  constructor
  · ext i j
    have h := congrArg (fun M : Matrix X (Y × Z) ℂ => M j (i,z)) lp
    simp only [Matrix.mul_apply, adjacentLeftFactor, Matrix.of_apply] at h
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, adjacentKraus, Matrix.of_apply,
      mul_comm] using h
  · ext i j
    have h := congrArg (fun M : Matrix Y (X × Z) ℂ => M i (j,z)) rp
    simpa only [Matrix.mul_apply, adjacentRightFactor, adjacentKraus, Matrix.of_apply] using h

/-- The left and right marginal Grams give the source and
target compressions of the Choi map. In complex coordinates the
left projector is transposed, which is its entrywise conjugate. -/
theorem applyAdjacentChoi_gram_compressions
    [DecidableEq X] [DecidableEq Y]
    (U : Matrix (X × Y) Z ℂ) (P A : Matrix X X ℂ) (Q : Matrix Y Y ℂ)
    (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (ip : IsIdempotentElem P) (iq : IsIdempotentElem Q) (a b : ℂ)
    (left : adjacentLeftFactor U * (adjacentLeftFactor U)ᴴ = a • P)
    (right : adjacentRightFactor U * (adjacentRightFactor U)ᴴ = b • Q) :
    applyAdjacentChoi (U * Uᴴ) (Pᵀ * A * Pᵀ) = applyAdjacentChoi (U * Uᴴ) A ∧
      Q * applyAdjacentChoi (U * Uᴴ) A * Q = applyAdjacentChoi (U * Uᴴ) A := by
  have support := adjacentKraus_marginal_support U P Q ip iq a b left right
  constructor
  · simp only [applyAdjacentChoi_gram_eq_kraus_sum]
    apply Finset.sum_congr rfl
    intro z _
    let V := adjacentKraus U z
    have hv := (support z).1
    have hadj : Pᵀ * Vᴴ = Vᴴ := by
      have h := congrArg Matrix.conjTranspose hv
      have same : Pᵀᴴ = Pᵀ := hp.transpose
      simpa only [Matrix.conjTranspose_mul, same] using h
    change V * ((Pᵀ * A * Pᵀ) * Vᴴ) = V * (A * Vᴴ)
    rw [Matrix.mul_assoc (Pᵀ * A) Pᵀ, hadj,
      Matrix.mul_assoc Pᵀ A, ← Matrix.mul_assoc V Pᵀ, hv]
  · simp only [applyAdjacentChoi_gram_eq_kraus_sum, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    let V := adjacentKraus U z
    have hv := (support z).2
    have hadj : Vᴴ * Q = Vᴴ := by
      have h := congrArg Matrix.conjTranspose hv
      have same : Qᴴ = Q := hq
      simpa only [Matrix.conjTranspose_mul, same] using h
    change Q * (V * (A * Vᴴ)) * Q = V * (A * Vᴴ)
    rw [← Matrix.mul_assoc Q V, hv, Matrix.mul_assoc V, Matrix.mul_assoc A, hadj]

end SymPlGH
