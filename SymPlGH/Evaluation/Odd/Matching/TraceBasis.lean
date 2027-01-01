module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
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
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The unitaries of a resolution into lines form a trace basis (Lemma 15.21)

Lemma 15.21, with its use in Theorem 15.22
(the stabiliser coordinates).

On `M_n` with the Hilbert–Schmidt form, unitaries `u_g` spanning pairwise orthogonal lines,
one for each of `n²` positions, satisfy `Tr(u_g^* u_h) = n [g = h]` (`traceBasis_orth`) and
expand every matrix: `A = n^{-1} Σ_g Tr(u_g^* A) u_g` (`traceBasis_expand`). The unitarity of
the `u_g` is `Matching.unitary_of_resolution`; the count `n²` is the dimension of the
resolved algebra.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix

variable {G n : Type} [Fintype G] [DecidableEq G] [Fintype n] [DecidableEq n]

/-- **(Lemma 15.21), orthogonality.** -/
theorem traceBasis_orth (u : G → Matrix n n ℂ) (unitary : ∀ g, (u g)ᴴ * u g = 1)
    (orth : ∀ g h, g ≠ h → ((u g)ᴴ * u h).trace = 0) (g h : G) :
    ((u g)ᴴ * u h).trace = if g = h then (Fintype.card n : ℂ) else 0 := by
  by_cases e : g = h
  · subst e; simp [unitary]
  · simp [e, orth g h e]

/-- **(Lemma 15.21), expansion.** `n²` pairwise orthogonal unitaries expand every matrix. -/
theorem traceBasis_expand [Nonempty n] (u : G → Matrix n n ℂ) (unitary : ∀ g, (u g)ᴴ * u g = 1)
    (orth : ∀ g h, g ≠ h → ((u g)ᴴ * u h).trace = 0)
    (card : Fintype.card G = Fintype.card n * Fintype.card n) (A : Matrix n n ℂ) :
    A = (Fintype.card n : ℂ)⁻¹ • ∑ g, ((u g)ᴴ * A).trace • u g := by
  have hd : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have read : ∀ (c : G → ℂ) (h : G), ((u h)ᴴ * ∑ g, c g • u g).trace = c h * Fintype.card n := by
    intro c h
    rw [Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, traceBasis_orth u unitary orth,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have indep : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc h
    have := read c h
    rw [hc, Matrix.mul_zero, trace_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hd
  have top := indep.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_matrix, Module.finrank_self, card, mul_one])
  have mem : A ∈ Submodule.span ℂ (Set.range u) := by rw [top]; exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [read, smul_smul, mul_comm (c g), ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end SymPlGH.Evaluation.Odd.Matching
