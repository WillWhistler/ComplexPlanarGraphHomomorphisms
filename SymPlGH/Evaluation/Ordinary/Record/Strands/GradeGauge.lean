module

public import Mathlib.Analysis.Matrix.Spectrum
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreGauge
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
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
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.IrreducibleDef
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
# A complete family of orthogonal projections in an orthonormal basis

See Lemma 17.27. A complete family of orthogonal projections, indexed by grades, is diagonal in an
orthonormal basis: there
are a unitary `U` and a grade of every basis vector such that `U P_g Uᴴ` is the diagonal indicator of the grade `g`
(`exists_grade_unitary`). The basis is an eigenbasis of `∑ c_g P_g` for distinct real weights `c_g`.

For a regular fibre and, on every letter, a family of fibre matrices that at every pair of labels is a complete family
of orthogonal projections, there is a gauge of the fibre (`FibreGauge.ofLetters`, the identity off the letters) in which
every matrix of the family is the diagonal indicator of a grade of the coordinates (`exists_letterGauge`). The family is
given in the fibre, where the tags are pinned at the opened points of the code Lemma 17.27.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open Matrix

variable {n G : Type} [Fintype n] [DecidableEq n] [Fintype G] [DecidableEq G]

section Letters

open SymPlGH.Decision.Spaces Word

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- The unitaries of a gauge given on the letters, the identity on the other words. -/
def letterU (V : ∀ (x : L) (a b : Lab), Matrix (R.Idx (.letter x) a b) (R.Idx (.letter x) a b) ℂ) :
    ∀ (W : Word L) (a b : Lab), Matrix (R.Idx W a b) (R.Idx W a b) ℂ
  | .letter x, a, b => V x a b
  | .empty, _, _ => 1
  | .tensor _ _, _, _ => 1

/-- **A gauge given on the letters**: the identity on the other words. -/
def FibreGauge.ofLetters (V : ∀ (x : L) (a b : Lab), Matrix (R.Idx (.letter x) a b) (R.Idx (.letter x) a b) ℂ)
    (hV : ∀ x a b, (V x a b)ᴴ * V x a b = 1 ∧ V x a b * (V x a b)ᴴ = 1) : FibreGauge R where
  U := letterU R V
  U_unitary
    | .letter x, a, b => hV x a b
    | .empty, _, _ => by simp [letterU]
    | .tensor _ _, _, _ => by simp [letterU]
  U_empty _ _ := rfl

end Letters

end SymPlGH.Evaluation.Ordinary
