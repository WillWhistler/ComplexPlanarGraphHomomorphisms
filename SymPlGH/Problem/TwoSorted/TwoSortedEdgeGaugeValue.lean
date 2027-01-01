module

public import SymPlGH.Problem.Two.TwoSorted

/-!
# Diagonal gauges on a two-sorted block

An edgewise left and right gauge can be collected at each vertex as
one unary factor per incident edge. The equations include parallel
edges and isolated vertices. They are the exact value component of
turning adjoinable side tables into a new rectangular block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {K : Type*} [CommSemiring K]

/-- Group an edge product by the fibre of its endpoint map. -/
theorem prod_weight_pow_fibreCount
    {E V : Type*} [Fintype E] [Fintype V]
    (endpoint : E → V) (weight : V → K) :
    (∏ v : V,
      weight v ^
        (Finset.univ.filter (fun e : E => endpoint e = v)).card) =
      ∏ e : E, weight (endpoint e) := by
  classical
  calc
    _ = ∏ v : V,
          ∏ e ∈ (Finset.univ : Finset E) with endpoint e = v,
            weight v := by
          apply Finset.prod_congr rfl
          intro v _
          simp only [Finset.prod_const]
    _ = ∏ e : E, weight (endpoint e) := by
          simpa using
            (Finset.prod_fiberwise'
              (Finset.univ : Finset E) endpoint weight)

/-- Incidence count on the declared left shore. -/
def GraphCode.leftDegree (g : GraphCode)
    (vertex : Fin g.leftVertices) : ℕ :=
  (Finset.univ.filter (fun e : Fin g.edges.length =>
    (g.edges.get e).1 = vertex.val)).card

/-- Incidence count on the declared right shore. -/
def GraphCode.rightDegree (g : GraphCode)
    (vertex : Fin g.rightVertices) : ℕ :=
  (Finset.univ.filter (fun e : Fin g.edges.length =>
    (g.edges.get e).2 = vertex.val)).card

/-- The left vertex factors equal the left factor on every edge. -/
theorem GraphCode.prod_leftGauge_eq_edgeGauge
    (g : GraphCode) (h : g.Valid)
    {leftColours : ℕ}
    (assignment : Fin g.leftVertices → Fin leftColours)
    (gauge : Fin leftColours → K) :
    (∏ vertex : Fin g.leftVertices,
      gauge (assignment vertex) ^ g.leftDegree vertex) =
      ∏ edge : Fin g.edges.length,
        gauge (assignment
          ⟨(g.edges.get edge).1, (h edge).1⟩) := by
  let endpoint : Fin g.edges.length → Fin g.leftVertices :=
    fun edge => ⟨(g.edges.get edge).1, (h edge).1⟩
  have hfibre := prod_weight_pow_fibreCount endpoint (gauge ∘ assignment)
  simpa [endpoint, GraphCode.leftDegree, Function.comp_def,
    Fin.ext_iff] using hfibre

/-- The right vertex factors equal the right factor on every edge. -/
theorem GraphCode.prod_rightGauge_eq_edgeGauge
    (g : GraphCode) (h : g.Valid)
    {rightColours : ℕ}
    (assignment : Fin g.rightVertices → Fin rightColours)
    (gauge : Fin rightColours → K) :
    (∏ vertex : Fin g.rightVertices,
      gauge (assignment vertex) ^ g.rightDegree vertex) =
      ∏ edge : Fin g.edges.length,
        gauge (assignment
          ⟨(g.edges.get edge).2, (h edge).2⟩) := by
  let endpoint : Fin g.edges.length → Fin g.rightVertices :=
    fun edge => ⟨(g.edges.get edge).2, (h edge).2⟩
  have hfibre := prod_weight_pow_fibreCount endpoint (gauge ∘ assignment)
  simpa [endpoint, GraphCode.rightDegree, Function.comp_def,
    Fin.ext_iff] using hfibre

end SymPlGH.TwoSorted
