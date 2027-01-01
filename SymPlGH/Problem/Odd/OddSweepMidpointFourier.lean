module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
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
# Fourier expression for a midpoint trace

Summing a triple of character tables over the ambient group keeps
precisely the midpoint triples. Applied to the squared phase weights,
this gives the fixed-state trace of a sweep.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexConjugate Classical

variable {A I : Type*} [AddCommGroup A] [Fintype A] [Fintype I]

/-- Summing products of character expansions at `2u`, `-u`, `-u` keeps only triples with `2 ψ_i =
    ψ_j + ψ_k`. -/
theorem sum_character_midpoint_triples (ψ : I → AddChar A ℂ) (f g h : I → ℂ) :
    (∑ u : A, (∑ i, f i * ψ i (2 • u)) * (∑ j, g j * ψ j (-u)) * (∑ k, h k * ψ k (-u))) =
    (Fintype.card A : ℂ) * ∑ i, ∑ j, ∑ k,
      if (2 : ℕ) • ψ i = ψ j + ψ k then f i * g j * h k else 0 := by
  let χ (i j k : I) := (2 : ℕ) • ψ i - (ψ j + ψ k)
  have character (u : A) (i j k : I) : χ i j k u = ψ i (2 • u) * ψ j (-u) * ψ k (-u) := by
    simp only [χ, two_nsmul, AddChar.sub_apply, AddChar.add_apply, AddChar.map_add_eq_mul, mul_assoc]
  calc
    _ = ∑ u : A, ∑ i : I, ∑ j : I, ∑ k : I, (f i * g j * h k) * χ i j k u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [mul_assoc, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [character]
      ring
    _ = ∑ i : I, ∑ j : I, ∑ k : I, ∑ u : A, (f i * g j * h k) * χ i j k u := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum, AddChar.sum_eq_ite]
      by_cases eq : (2 : ℕ) • ψ i = ψ j + ψ k
      · simp [χ, eq, mul_comm]
      · have different : χ i j k ≠ 0 := sub_ne_zero.mpr eq
        simp [different, eq]

/-- The trace of the squared phase weights on the fixed states.
The midpoints are unique where they exist in the spectrum. -/
theorem fixed_phase_sum_eq_midpoint_fourier {S : Type*} [Fintype S]
    (ψ : I → AddChar A ℂ) (θ : I → ℂ) (legs : S ≃ I × I) (hub : S → I)
    (step : S → S) (weight : S → ℂ)
    (fixed : ∀ t, step t = t ↔ (2 : ℕ) • ψ (hub t) = ψ (legs t).1 + ψ (legs t).2)
    (unique : ∀ t i, (2 : ℕ) • ψ i = ψ (legs t).1 + ψ (legs t).2 → i = hub t)
    (phases : ∀ t, weight t = θ (hub t) ^ 2 * conj (θ (legs t).1) * conj (θ (legs t).2)) :
    (∑ t, if step t = t then weight t ^ 2 else 0) =
      (∑ u : A, (∑ i, θ i ^ 4 * ψ i (2 • u)) *
        (∑ j, conj (θ j) ^ 2 * ψ j (-u)) * (∑ k, conj (θ k) ^ 2 * ψ k (-u))) /
        (Fintype.card A : ℂ) := by
  rw [sum_character_midpoint_triples]
  have count : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card A : ℂ), mul_div_cancel_right₀ _ count]
  let f (i j k : I) : ℂ :=
    if (2 : ℕ) • ψ i = ψ j + ψ k then θ i ^ 4 * conj (θ j) ^ 2 * conj (θ k) ^ 2 else 0
  have reorder : (∑ i : I, ∑ j : I, ∑ k : I, f i j k) = ∑ j : I, ∑ k : I, ∑ i : I, f i j k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  change (∑ t, if step t = t then weight t ^ 2 else 0) = ∑ i : I, ∑ j : I, ∑ k : I, f i j k
  rw [reorder]
  refine Eq.trans ?_ (Fintype.sum_prod_type (fun p : I × I => ∑ i : I, f i p.1 p.2))
  apply Fintype.sum_equiv legs
  intro t
  unfold f
  rw [Finset.sum_eq_single (hub t)]
  · by_cases eq : step t = t
    · rw [ite_eq_left eq, ite_eq_left ((fixed t).mp eq), phases]
      ring
    · rw [ite_eq_right eq, ite_eq_right (fun h => eq ((fixed t).mpr h))]
  · intro i _ different
    exact ite_eq_right (fun h => different (unique t i h))
  · simp

end SymPlGH.TwoSorted
