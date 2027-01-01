module

public import SymPlGH.Core.AffinePolynomialTopology
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Irreducible
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Topology.WithTopology

/-!
# Affine polynomial images of independent infinite grids

An independent infinite set of choices in every coordinate is dense
in affine space over an infinite field. The full affine space is
irreducible. These facts apply to fixed products of edge parameters.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical

variable {I K : Type*} [Field K]

/-- A product of infinite sets is dense in the affine polynomial topology. -/
theorem dense_affinePolynomialTopology_of_infinite_grid
    (S : I → Set K) (infinite : ∀ i, (S i).Infinite) :
    @Dense (I → K) (affinePolynomialTopology I K) (Set.univ.pi S) := by
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  intro x
  rw [affinePolynomialTopology_closure_eq]
  intro p vanishes
  rw [show p = 0 from MvPolynomial.funext_set S infinite vanishes]
  exact map_zero _

/-- Polynomial affine space over an infinite field is irreducible. -/
theorem isIrreducible_affinePolynomialTopology [Infinite K] :
    @IsIrreducible (I → K) (affinePolynomialTopology I K) Set.univ := by
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  refine ⟨Set.univ_nonempty, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro A B closedA closedB covers
  by_contra! misses
  have separate (S : Set (I → K)) (closed : IsClosed S) (miss : ¬ Set.univ ⊆ S) :
      ∃ p : MvPolynomial I K, p ∈ vanishingPolynomials S ∧ p ≠ 0 := by
    obtain ⟨x, _, outside⟩ := Set.not_subset.mp miss
    rw [← (isClosed_affinePolynomialTopology_iff S).mp closed, mem_polynomialClosure_iff] at outside
    push Not at outside
    obtain ⟨p, vanishes, live⟩ := outside
    exact ⟨p, vanishes, fun h => live (h.symm ▸ map_zero _)⟩
  obtain ⟨p, pZero, hp⟩ := separate A closedA misses.1
  obtain ⟨q, qZero, hq⟩ := separate B closedB misses.2
  apply mul_ne_zero hp hq
  apply MvPolynomial.funext_set (fun _ => Set.univ) (fun _ => Set.infinite_univ)
  intro x _
  rw [map_mul]
  rcases covers (Set.mem_univ x) with inside | inside
  · rw [pZero _ inside, zero_mul, map_zero]
  · rw [qZero _ inside, mul_zero, map_zero]

end SymPlGH
