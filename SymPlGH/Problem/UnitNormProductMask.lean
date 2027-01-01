module

public import PlanarHom.ProductCompatibility
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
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
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Product interpolation of unit-magnitude entries

If all magnitudes are at most one, a product has magnitude one
exactly when every factor does. Interpolation can therefore retain
just the entries of magnitude one while preserving their phases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.ProductCompatibility

/-- Retain entries of magnitude one in the supplied embedding. -/
def unitNormPart {I K : Type} [Field K] (ι : K →+* ℂ) (A : I → K) (i : I) : K :=
  if ‖ι (A i)‖ = 1 then A i else 0

/-- The unit norm part of a zero entry is zero. -/
theorem unitNormPart_zero {I K : Type} [Field K] (ι : K →+* ℂ) (A : I → K)
    {i : I} (h : A i = 0) : unitNormPart ι A i = 0 := by
  simp [unitNormPart, h]

private theorem listProd_unitInterval (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.prod ∧ xs.prod ≤ 1 ∧ (xs.prod = 1 ↔ ∀ x ∈ xs, x = 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
    obtain ⟨hxs0, hxs1, hxs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have boundX : x * xs.prod ≤ x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hxs1 hx0
    have boundTail : x * xs.prod ≤ xs.prod := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1 hxs0
    simp only [List.prod_cons]
    refine ⟨mul_nonneg hx0 hxs0, boundX.trans hx1, ?_⟩
    constructor
    · intro eq y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_antisymm hx1 (eq ▸ boundX)
      · exact hxs.mp (le_antisymm hxs1 (eq ▸ boundTail)) y hy
    · intro all
      rw [all x List.mem_cons_self, hxs.mpr (fun y hy => all y (List.mem_cons_of_mem x hy)), one_mul]

private theorem norm_list_prod {I K : Type} [Field K] (ι : K →+* ℂ) (A : I → K)
    (word : List I) :
    ‖ι (word.map A).prod‖ = (word.map (fun i => ‖ι (A i)‖)).prod := by
  induction word with
  | nil => simp
  | cons i word ih => simp only [List.map_cons, List.prod_cons, map_mul, norm_mul, ih]

private theorem normListProd_eq_one {I K : Type} [Field K] (ι : K →+* ℂ) (A : I → K)
    (h : ∀ i, ‖ι (A i)‖ ≤ 1) (word : List I) :
    ‖ι (word.map A).prod‖ = 1 ↔ ∀ i ∈ word, ‖ι (A i)‖ = 1 := by
  rw [norm_list_prod]
  have interval (x : ℝ) (hx : x ∈ word.map (fun i => ‖ι (A i)‖)) :
      0 ≤ x ∧ x ≤ 1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨norm_nonneg _, h i⟩
  refine ((listProd_unitInterval _ interval).2.2).trans ?_
  constructor
  · intro hm i hi
    exact hm _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro hm x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hm i hi

/-- The product of the retained entries is read from the original product. -/
theorem unitNormPart_product {I K : Type} [Field K] (ι : K →+* ℂ) (A : I → K)
    (h : ∀ i, ‖ι (A i)‖ ≤ 1) (word : List I) :
    (word.map (unitNormPart ι A)).prod =
      if ‖ι (word.map A).prod‖ = 1 then (word.map A).prod else 0 := by
  classical
  by_cases eq : ‖ι (word.map A).prod‖ = 1
  · rw [ite_eq_left eq]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    exact ite_eq_left ((normListProd_eq_one ι A h word).mp eq i hi)
  · rw [ite_eq_right eq]
    have bad : ¬ ∀ i ∈ word, ‖ι (A i)‖ = 1 :=
      fun all => eq ((normListProd_eq_one ι A h word).mpr all)
    push Not at bad
    obtain ⟨i, hi, hbad⟩ := bad
    exact List.prod_eq_zero_iff.mpr
      (List.mem_map.mpr ⟨i, hi, ite_eq_right hbad⟩)

/-- Keeping the unit-magnitude entries requires only exact product
interpolation with the original alphabet. -/
theorem unitNormPart_hasProductMaps {I K : Type} [Field K]
    (ι : K →+* ℂ) (A : I → K) (h : ∀ i, ‖ι (A i)‖ ≤ 1) :
    HasProductMaps A (unitNormPart ι A) := by
  apply hasProductMaps_of_compatible
  intro xs ys _ _ _ equal
  rw [unitNormPart_product ι A h xs, unitNormPart_product ι A h ys, equal]

end SymPlGH.GHStatement
