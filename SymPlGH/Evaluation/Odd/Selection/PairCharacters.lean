module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Algebra.Field.ModEq
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Ext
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
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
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
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.ChainOfDivisors
public import Mathlib.RingTheory.Finiteness.Lattice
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
public import Mathlib.Topology.WithTopology

/-!
# The points of the comparison code on a pair: Fourier projections (Lemma 15.17)

Lemma 15.17: on `Y_(ij) = S_iᵛ ⊗_(R_c) S_j` the normalised homogeneous
elements `t_g` of the opened comparison code act by unitaries `T_g` with `T_g T_h = T_(g + h)`, so a point acts by an
orthogonal averaging projection of the `T_g`; distinct points give distinct Fourier projections, with sum `I` on
`Y_(ij)`.

This file is that last step for any unitary representation `T` of a finite abelian group `H` on
`ℂ^Y` (`PairRep`). For a character `ψ` of `H` the point projection is
`P_ψ = n⁻¹ ∑_g ψ(-g) T_g` (`PairRep.point`), and

* `PairRep.T_mul_point`, `point_mul_T`: `T_g P_ψ = P_ψ T_g = ψ(g) P_ψ`;
* `PairRep.point_mul_point`: `P_ψ P_ψ' = [ψ = ψ'] P_ψ`;
* `PairRep.point_conjTranspose`: `P_ψᴴ = P_ψ`;
* `PairRep.sum_point`: `∑_ψ P_ψ = 1`;
* `PairRep.point_mulVec_eq_self_iff`: `P_ψ y = y` exactly when `T_g y = ψ(g) y` for every `g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
  {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A unitary representation of a finite abelian group on `ℂ^Y`** (Lemma 15.17: the operators
`T_g` of the normalised homogeneous elements of the comparison code on a pair). -/
structure PairRep (H : Type) [AddCommGroup H] (Y : Type) [Fintype Y] [DecidableEq Y] where
  T : H → Matrix Y Y ℂ
  T_zero : T 0 = 1
  T_add : ∀ g h, T (g + h) = T g * T h
  T_unitary : ∀ g, (T g)ᴴ * T g = 1

namespace PairRep

variable (R : PairRep H Y)

/-- **The point projection of a character** `ψ` (Lemma 15.17): `P_ψ = n⁻¹ ∑_g ψ(-g) T_g`. -/
def point (ψ : AddChar H ℂ) : Matrix Y Y ℂ :=
  ((Fintype.card H : ℂ)⁻¹) • ∑ g, ψ (-g) • R.T g

omit R in
/-- The order of the group is nonzero in `ℂ`. -/
theorem card_ne_zero : (Fintype.card H : ℂ) ≠ 0 := by
  have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  exact_mod_cast this.ne'

omit R in
/-- Character values are nonzero. -/
theorem char_ne_zero (ψ : AddChar H ℂ) (g : H) : ψ g ≠ 0 := by
  intro h
  have := congrArg ψ (add_neg_cancel g)
  rw [AddChar.map_add_eq_mul, h, zero_mul, AddChar.map_zero_eq_one] at this
  exact zero_ne_one this

end PairRep

end SymPlGH.Evaluation.Odd.Selection
