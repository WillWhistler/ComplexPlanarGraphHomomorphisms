module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Vec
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
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Module.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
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
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Ordered products of two projection partitions

A constant trace overlap makes the ordered products an isometric
chart in Hilbert–Schmidt coordinates. Reversing the order gives a
change of chart with a four-projection trace as its coefficient.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open Matrix
open scoped Classical Matrix ComplexOrder

variable {I A B C D : Type*} [Fintype I]

/-- The column at `(a, b)` is the scaled vectorization of `P a * Q b`. -/
def projectionProductChart (s : ℂ) (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ) :
    Matrix (I × I) (A × B) ℂ :=
  Matrix.of fun x ab => s * (P ab.1 * Q ab.2).vec x
/-- The overlap of two projection product charts at `(ab, cd)` is `|s|²` times the trace of `(P a Q
    b)ᴴ (U c V d)`. -/
theorem projectionProductChart_overlap (s : ℂ)
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ)
    (U : C → Matrix I I ℂ) (V : D → Matrix I I ℂ) (ab : A × B) (cd : C × D) :
    ((projectionProductChart s P Q)ᴴ * projectionProductChart s U V) ab cd =
      (star s * s) * ((P ab.1 * Q ab.2)ᴴ * (U cd.1 * V cd.2)).trace := by
  rw [Matrix.mul_apply, ← Matrix.star_vec_dotProduct_vec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [projectionProductChart, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul,
    Pi.star_apply]
  ring


/-- The exact Hilbert–Schmidt scale for two orthogonal partitions
with constant trace overlap. -/
theorem projectionProductChart_isometry [DecidableEq A] [DecidableEq B] (s : ℂ)
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ)
    (hermP : ∀ a, (P a)ᴴ = P a) (hermQ : ∀ b, (Q b)ᴴ = Q b)
    (mulP : ∀ a a', P a * P a' = if a = a' then P a else 0)
    (mulQ : ∀ b b', Q b * Q b' = if b = b' then Q b else 0)
    (balance : ∀ a b, (star s * s) * (P a * Q b).trace = 1) :
    (projectionProductChart s P Q)ᴴ * projectionProductChart s P Q = 1 := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp only [projectionProductChart_overlap, Matrix.conjTranspose_mul, hermP, hermQ,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P a), ← Matrix.mul_assoc (Q b), Matrix.trace_mul_comm _ (Q b'),
    ← Matrix.mul_assoc (Q b'), mulP, mulQ, Matrix.one_apply]
  simp only [Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hb : b = b'
  · simp only [ha,hb,ite_true,and_self,Matrix.trace_mul_comm (Q b')]
    exact balance a' b'
  · simp [ha,hb,Ne.symm hb]
  · simp [ha,hb]
  · simp [ha,hb,Ne.symm hb]

/-- Read the change from the left-first chart to the right-first
chart on their original named columns. -/
theorem projectionProductChart_reverse_overlap (s : ℂ)
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ)
    (hermP : ∀ a, (P a)ᴴ = P a) (hermQ : ∀ b, (Q b)ᴴ = Q b)
    (out : B × A) (input : A × B) :
    ((projectionProductChart s Q P)ᴴ * projectionProductChart s P Q) out input =
      (star s * s) * (P out.2 * Q out.1 * P input.1 * Q input.2).trace := by
  simp only [projectionProductChart_overlap, Matrix.conjTranspose_mul, hermP, hermQ, Matrix.mul_assoc]

/-- An isometric overlap identifies the original chart after the
change of columns. -/
theorem isometry_mul_overlap_eq {X Y Z : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [DecidableEq Z]
    (J : Matrix X Y ℂ) (K : Matrix X Z ℂ)
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (overlapIso : (Jᴴ * K)ᴴ * (Jᴴ * K) = 1) : J * (Jᴴ * K) = K := by
  let T := Jᴴ * K
  let V := J * T
  change Tᴴ * T = 1 at overlapIso
  have iso : Vᴴ * V = 1 := by
    simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Jᴴ, jIso, Matrix.one_mul, overlapIso]
  have read : Vᴴ * K = 1 := by
    rw [show V = J * T from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    exact overlapIso
  have back : Kᴴ * V = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose read
  have zero : (V - K)ᴴ * (V - K) = 0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, iso, read, back,
      kIso, sub_self]
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp zero)

end SymPlGH
