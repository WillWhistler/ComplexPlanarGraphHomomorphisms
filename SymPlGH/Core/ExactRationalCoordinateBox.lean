module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Exact coordinate boxes in complex parameter spaces

Every open neighbourhood of a complex tuple contains a product of
infinite rational sets in its real and imaginary coordinates.
Keeping the real coordinates off zero makes every parameter a unit.
-/

@[expose] public section

namespace SymPlGH

open Filter Set
open scoped Topology

/-- Tuples with rational real and imaginary coordinates are dense. -/
theorem denseRange_complexRationalTuple (τ : Type*) :
    DenseRange (fun p : τ → ℚ × ℚ => fun t => (p t).1 + Complex.I * ((p t).2 : ℂ)) := by
  have realDense : DenseRange (fun r : ℚ => (r : ℝ)) := Rat.denseRange_cast
  have pairs := realDense.prodMap realDense
  have complexDense :
      DenseRange (fun p : ℚ × ℚ => (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) := by
    have dense := Complex.equivRealProdCLM.symm.surjective.denseRange.comp pairs
      Complex.equivRealProdCLM.symm.continuous
    convert dense using 1
    funext p
    rcases p with ⟨a, b⟩
    simp [Complex.equivRealProdCLM_symm_apply, mul_comm Complex.I]
  exact DenseRange.piMap (fun _ : τ => complexDense)

end SymPlGH
