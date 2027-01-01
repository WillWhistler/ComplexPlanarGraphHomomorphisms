module

public import SymPlGH.Problem.Twin.TwinSplitNumberedGraph
public import SymPlGH.Statement.FiniteGraphCode
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.MixedEvaluationSemantics
public import PlanarHom.MixedEvaluationProblem
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
public import PlanarHom.MixedLabelExpansionReductions
public import PlanarHom.ProductInterpolationReductions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unit-product interpolation for the twin indicator

If a supplied matrix has entry one exactly within twin classes, and
an equal-length product of its entries equals one exactly when every
factor equals one, the exact product-interpolation machine recovers
the class indicator. The normalized Gram matrix is the
intended source of these hypotheses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.ProductCompatibility
open Classical

/-- Unit-product detection supplies the collision condition of the
physical product-interpolation reduction. -/
theorem hasProductMaps_unitIndicator
    {I K : Type} [Field K] (A : I → K)
    (hunit : ∀ xs : List I,
      (xs.map A).prod = 1 ↔ ∀ i ∈ xs, A i = 1) :
    HasProductMaps A
      (fun i => if A i = 1 then (1 : K) else 0) := by
  apply hasProductMaps_of_compatible
  have hindicator (xs : List I) :
      (xs.map (fun i => if A i = 1 then (1 : K) else 0)).prod =
        if (∀ i ∈ xs, A i = 1) then 1 else 0 := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      by_cases hi : A i = 1
      · simp [hi, ih]
      · simp [hi]
  intro xs ys _ _ _ heq
  rw [hindicator xs, hindicator ys]
  have hiff :
      (∀ i ∈ xs, A i = 1) ↔
        (∀ i ∈ ys, A i = 1) := by
    constructor
    · intro hx
      apply (hunit ys).mp
      rw [← heq]
      exact (hunit xs).mpr hx
    · intro hy
      apply (hunit xs).mp
      rw [heq]
      exact (hunit ys).mpr hy
  by_cases hx : ∀ i ∈ xs, A i = 1
  · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (hiff.mpr hy))]

/-- A multiplicative nonnegative size map proves the unit-product
test when every listed value has size at most one and size one forces
the value itself to be one. -/
theorem unitProduct_of_contracting_monoidHom
    {I K : Type} [Field K] (A : I → K)
    (size : K →* NNReal)
    (hbound : ∀ i, size (A i) ≤ 1)
    (hdetect : ∀ i, size (A i) = 1 → A i = 1) :
    ∀ xs : List I,
      (xs.map A).prod = 1 ↔ ∀ i ∈ xs, A i = 1 := by
  intro xs
  constructor
  · intro hprod i hi
    have hsize :
        (xs.map (fun j => size (A j))).prod = 1 := by
      have hmap := size.map_list_prod (xs.map A)
      simp only [List.map_map, Function.comp_def] at hmap
      rw [hprod, map_one] at hmap
      exact hmap.symm
    have hlist :
        (xs.map (fun j => size (A j))).prod =
          ∏ j : Fin xs.length, size (A (xs.get j)) := by
      have hwords :
          xs.map (fun j => size (A j)) =
            List.ofFn (fun j : Fin xs.length =>
              size (A (xs.get j))) := by
        simpa only [List.map_ofFn, Function.comp_def] using
          congrArg (List.map (fun j => size (A j)))
            (List.ofFn_get xs).symm
      rw [hwords]
      exact List.prod_ofFn
    rw [hlist] at hsize
    have hall :=
      (Finset.prod_eq_one_iff_of_le_one
        (s := Finset.univ)
        (f := fun j : Fin xs.length => size (A (xs.get j)))
        (by intro j _; exact hbound _)).mp hsize
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi
    rw [← hj]
    exact hdetect _ (hall j (Finset.mem_univ j))
  · intro hall
    have hones : xs.map A = List.replicate xs.length 1 := by
      apply List.eq_replicate_iff.mpr
      constructor
      · simp
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hall i hi
    rw [hones]
    simp

end SymPlGH.GHStatement
