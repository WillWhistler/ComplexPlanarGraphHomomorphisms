module

public import SymPlGH.Problem.OrbitClassWeightedPin

/-!
# One rooted-query polynomial for a colour restriction

The exact orbit-weighted combination of class indicators is itself a
finite rooted-query polynomial. Its monomials are fixed planar tests,
so the batch writer and fixed-field recovery programs apply
without an additional query scheduler.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

noncomputable section

/-- The value of a flattened list of polynomials is the sum of their values. -/
theorem rootedPolynomialValue_flatten {q : ℕ}
    (P : Presentation q)
    (polynomials : List (RootedQueryPolynomial P))
    (colour : Fin q) :
    rootedPolynomialValue P polynomials.flatten colour =
      (polynomials.map (fun poly =>
        rootedPolynomialValue P poly colour)).sum := by
  induction polynomials with
  | nil => simp [rootedPolynomialValue]
  | cons poly rest ih =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons]
      rw [rootedPolynomialValue_append, ih]

/-- A single finite list of actual rooted planar tests with the
required rational orbit proportions baked into its coefficients. -/
def selectedOrbitPolynomial {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q)) :
    RootedQueryPolynomial P :=
  (((Finset.univ : Finset (OrbitClass P)).toList).map
    (fun c => rootedPolynomialScale P
      (orbitClassSelectionWeight P selected c)
      (orbitClassIndicatorPolynomial P c))).flatten

/-- The selected orbit polynomial takes at `colour` the selection weight of the orbit class of
    `colour`. -/
theorem rootedPolynomialValue_selectedOrbitPolynomial {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q))
    (colour : Fin q) :
    rootedPolynomialValue P
        (selectedOrbitPolynomial P selected) colour =
      orbitClassSelectionWeight P selected
        (orbitClassOf P colour) := by
  rw [selectedOrbitPolynomial, rootedPolynomialValue_flatten]
  simp only [List.map_map, Function.comp_def,
    rootedPolynomialValue_scale,
    rootedPolynomialValue_indicator,
    orbitClassIndicator_eq_indicator]
  rw [Finset.sum_map_toList]
  simp

/-- On a connected planar host, the selected polynomial's actual
planar GH query values sum to the root-colour-restricted value. -/
theorem selectedOrbitPolynomial_query_recovery {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q))
    (input : PlaneGraphInput)
    (root : Fin input.val.vertices)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected) :
    ((selectedOrbitPolynomial P selected).map (fun term =>
      term.1 * value P
        (attachRootedTests term.2 input root))).sum =
      ∑ colour ∈ selected,
        rootedValueAt P input root colour := by
  rw [rootedPolynomial_query_recovery]
  simp_rw [rootedPolynomialValue_selectedOrbitPolynomial]
  rw [rootedValueAt_sum_selected_eq_weighted_orbits P input root
    hconnected selected]
  calc
    (∑ colour : Fin q,
        rootedValueAt P input root colour *
          orbitClassSelectionWeight P selected
            (orbitClassOf P colour)) =
      ∑ colour : Fin q,
        ∑ c : OrbitClass P,
          if orbitClassOf P colour = c then
            rootedValueAt P input root colour *
              orbitClassSelectionWeight P selected c else 0 := by
      apply Finset.sum_congr rfl
      intro colour _
      simp [mul_comm]
    _ = ∑ c : OrbitClass P,
        ∑ colour : Fin q,
          if orbitClassOf P colour = c then
            rootedValueAt P input root colour *
              orbitClassSelectionWeight P selected c else 0 :=
        Finset.sum_comm
    _ = ∑ c : OrbitClass P,
        orbitClassSelectionWeight P selected c *
          orbitClassRootedValue P input root c := by
      apply Finset.sum_congr rfl
      intro c _
      unfold orbitClassRootedValue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro colour _
      split_ifs <;> ring

/-- The costed fixed query and recovery programs compute a
selected root-colour contribution on connected nonempty hosts. -/
theorem selectedOrbitPolynomial_atZero_costed_recovery {q : ℕ}
    (P : Presentation q) (selected : Finset (Fin q))
    (input : NonemptyPlaneGraphInput)
    (hconnected : (input.val.val.toGraph
      (Classical.choose input.val.property)).Preconnected) :
    (rootedPolynomialRecoverProgram P
      (selectedOrbitPolynomial P selected)).run
        (((rootedPolynomialQueriesAtZeroProgram P
          (selectedOrbitPolynomial P selected)).run input).map
            (value P)) =
      ∑ colour ∈ selected,
        rootedValueAt P input.val ⟨0, input.property⟩ colour := by
  let poly := selectedOrbitPolynomial P selected
  have hlength : poly.length =
      (((rootedPolynomialQueriesAtZeroProgram P poly).run input).map
        (value P)).length := by
    simp [rootedPolynomialQueriesAtZeroProgram_run,
      rootedPolynomialQueriesAtZero]
  rw [rootedPolynomialRecoverProgram_run_of_length P poly _ hlength]
  rw [rootedPolynomialQueriesAtZeroProgram_run]
  have hzip : rootedPolynomialRecover P poly
        ((rootedPolynomialQueriesAtZero P poly input).map (value P)) =
      (poly.map (fun term => term.1 *
        value P (attachTestsAtZero term.2 input))).sum := by
    induction poly with
    | nil => rfl
    | cons term rest ih =>
        change term.1 * value P (attachTestsAtZero term.2 input) +
            rootedPolynomialRecover P rest
              ((rootedPolynomialQueriesAtZero P rest input).map (value P)) =
          term.1 * value P (attachTestsAtZero term.2 input) +
            (rest.map (fun term => term.1 *
              value P (attachTestsAtZero term.2 input))).sum
        rw [ih]
  rw [hzip]
  exact selectedOrbitPolynomial_query_recovery P selected input.val
    ⟨0, input.property⟩ hconnected

end
end SymPlGH.GHStatement
