module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeFielded
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedTypedRecord

/-!
# Numeric incidence-mark rows

The public two-sorted edge list determines one row of zero labels per
vertex, with one label for each incident edge occurrence. This module
identifies those numeric rows with the typed unary-mark input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {α : Type*}

open scoped Classical

private theorem length_filter_eq_sum (xs : List α) (p : α → Bool) :
    (xs.filter p).length =
      (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hp : p x <;> simp [hp, ih, Nat.add_comm]

private theorem length_filter_ofFn_eq_card
    {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length =
      (Finset.univ.filter (fun i : Fin n => p (f i) = true)).card := by
  rw [length_filter_eq_sum]
  simp only [List.map_ofFn, List.sum_ofFn]
  simp

/-- The degree of a left vertex is the number of edges with that left endpoint. -/
theorem GraphCode.leftDegree_eq_filterLength
    (g : GraphCode) (vertex : Fin g.leftVertices) :
    g.leftDegree vertex =
      (g.edges.filter (fun edge => decide (edge.1 = vertex.val))).length := by
  have h := length_filter_ofFn_eq_card
    (f := g.edges.get)
    (p := fun edge : ℕ × ℕ => decide (edge.1 = vertex.val))
  simpa [GraphCode.leftDegree, List.ofFn_get] using h.symm

/-- The degree of a right vertex is the number of edges with that right endpoint. -/
theorem GraphCode.rightDegree_eq_filterLength
    (g : GraphCode) (vertex : Fin g.rightVertices) :
    g.rightDegree vertex =
      (g.edges.filter (fun edge => decide (edge.2 = vertex.val))).length := by
  have h := length_filter_ofFn_eq_card
    (f := g.edges.get)
    (p := fun edge : ℕ × ℕ => decide (edge.2 = vertex.val))
  simpa [GraphCode.rightDegree, List.ofFn_get] using h.symm

/-- Left rows in public vertex order, each containing one zero label
per incident edge occurrence. -/
def GraphCode.leftIncidenceRows (g : GraphCode) : MarkRows :=
  (List.range g.leftVertices).map fun vertex =>
    List.replicate
      ((g.edges.filter (fun edge => decide (edge.1 = vertex))).length) 0

/-- Right rows in public vertex order. -/
def GraphCode.rightIncidenceRows (g : GraphCode) : MarkRows :=
  (List.range g.rightVertices).map fun vertex =>
    List.replicate
      ((g.edges.filter (fun edge => decide (edge.2 = vertex))).length) 0

/-- The left incidence row of each left vertex is a list of zeros whose length is the degree of
    that vertex. -/
theorem GraphCode.leftIncidenceRows_eq_ofFn (g : GraphCode) :
    g.leftIncidenceRows =
      List.ofFn (fun vertex : Fin g.leftVertices =>
        List.replicate (g.leftDegree vertex) 0) := by
  apply List.ext_getElem
  · simp [GraphCode.leftIncidenceRows]
  · intro index hi hj
    simp [GraphCode.leftIncidenceRows,
      GraphCode.leftDegree_eq_filterLength]

/-- The right incidence row of each right vertex is a list of zeros whose length is the degree of
    that vertex. -/
theorem GraphCode.rightIncidenceRows_eq_ofFn (g : GraphCode) :
    g.rightIncidenceRows =
      List.ofFn (fun vertex : Fin g.rightVertices =>
        List.replicate (g.rightDegree vertex) 0) := by
  apply List.ext_getElem
  · simp [GraphCode.rightIncidenceRows]
  · intro index hi hj
    simp [GraphCode.rightIncidenceRows,
      GraphCode.rightDegree_eq_filterLength]

/-- The numeric record that the costed writer will print. -/
def incidenceGaugeRecord (input : PlaneInput) :
    PlaneInput × (MarkRows × MarkRows) :=
  (input,
    (input.val.leftIncidenceRows,
      input.val.rightIncidenceRows))

/-- The numeric record is exactly the official typed mark record. -/
theorem incidenceGaugeRecord_eq_publicRecord
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftGauge : Fin leftColours → P.field.K)
    (rightGauge : Fin rightColours → P.field.K)
    (input : PlaneInput) :
    incidenceGaugeRecord input =
      (incidenceGaugeInput P leftGauge rightGauge input).publicRecord := by
  simp [incidenceGaugeRecord, FieldedInput.publicRecord,
    incidenceGaugeInput,
    GraphCode.leftIncidenceRows_eq_ofFn,
    GraphCode.rightIncidenceRows_eq_ofFn]

end SymPlGH.TwoSorted
