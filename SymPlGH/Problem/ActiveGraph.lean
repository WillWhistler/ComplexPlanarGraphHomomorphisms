module

public import SymPlGH.Problem.IsolateWeightTransfer
public import SymPlGH.Problem.Twin.TwinSplitExpandedGraph
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Restricting a plane multigraph to active vertices

The active graph retains every edge occurrence and deletes only
vertices that meet no edge. The deleted vertices contribute one
factor of the colour count each to an unweighted graph-homomorphism
sum. The graph restriction preserves an actual plane drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- The same edge occurrences with only incident vertices retained. -/
def activeGraph {V E : Type} (G : MultiGraph V E) :
    MultiGraph {v : V // GraphIncident G v} E where
  src edge := ⟨G.src edge, edge, Or.inl rfl⟩
  dst edge := ⟨G.dst edge, edge, Or.inr rfl⟩

/-- Every vertex of the active graph has an actual edge end. -/
theorem activeGraph_noIsolates {V E : Type}
    (G : MultiGraph V E) :
    Function.Surjective (endVertex (activeGraph G)) := by
  rintro ⟨vertex, hvertex⟩
  obtain ⟨edge, hsrc | hdst⟩ := hvertex
  · refine ⟨(edge, false), ?_⟩
    exact Subtype.ext hsrc
  · refine ⟨(edge, true), ?_⟩
    exact Subtype.ext hdst

/-- Restricting a plane drawing to its incident vertices keeps every
edge curve and remains crossing-free, including at loops. -/
theorem activeGraph_isPlane {V E : Type}
    (G : MultiGraph V E) (hplane : G.IsPlane) :
    (activeGraph G).IsPlane := by
  obtain ⟨drawing⟩ := hplane
  refine ⟨{
    point := fun v => drawing.point v.1
    point_injective := fun a b h =>
      Subtype.ext (drawing.point_injective h)
    curve := drawing.curve
    curve_zero := ?_
    curve_one := ?_
    interior_injective := drawing.interior_injective
    interior_avoids := ?_
  }⟩
  · intro edge
    exact drawing.curve_zero edge
  · intro edge
    exact drawing.curve_one edge
  · intro edge t ht vertex
    exact drawing.interior_avoids edge t ht vertex.1

/-- Deleting isolated vertices multiplies the active graph's labelled
sum by one colour-count factor per deleted vertex. -/
theorem labelledMultigraphValue_isolate_factor
    {V E C K : Type} [Fintype V] [Fintype E] [Fintype C]
    [DecidableEq V] [CommSemiring K] (G : MultiGraph V E)
    (table : E → C → C → K) :
    labelledMultigraphValue G table =
      (Fintype.card C : K) ^
          Fintype.card {v : V // ¬GraphIncident G v} *
        labelledMultigraphValue (activeGraph G) table := by
  have h := vertexWeightedGraphSum_isolate_factor G table
    (fun _ _ => (1 : K))
  convert h using 1
  · unfold labelledMultigraphValue vertexWeightedGraphSum
    apply Finset.sum_congr (by ext; simp)
    intro assignment _
    simp
  · have hiso :
        (∏ vertex : {v : V // ¬GraphIncident G v},
          ∑ colour : C, (1 : K)) =
        (Fintype.card C : K) ^
          Fintype.card {v : V // ¬GraphIncident G v} := by
      simp
    rw [hiso]
    congr 1
    unfold labelledMultigraphValue
    apply Finset.sum_congr (by ext; simp)
    intro assignment _
    simp [activeGraph]

end SymPlGH.GHStatement
