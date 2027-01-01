module

public import SymPlGH.Problem.Matching.MatchingGraphBridge

/-!
# Zero-weight placeholders for loop edge rows

Pfaffian graph edges have distinct endpoints. A loop edge row can never be
chosen by a one-hot matching assignment. With at least two graph vertices,
we may represent each loop row by a fixed non-loop edge of weight zero.
This retains every original edge-row index, including parallel edges.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- A zero-weight edge between the first two vertices, used only as the
placeholder for a loop row. -/
def dummyZeroEdge {K : Type} [Zero K] {m : ℕ} (hpositive : 0 < m) :
    Edge K (2 * m) where
  source := ⟨0, by omega⟩
  target := ⟨1, by omega⟩
  distinct := by
    intro heq
    have hval : (0 : ℕ) = 1 := by
      simpa using congrArg Fin.val heq
    omega
  weight := 0

/-- A graph edge for every right row. Non-loop rows retain their endpoints
and weight; loop rows become zero-weight placeholder edges. -/
def weightedGraphEdgesWithLoopZeros {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hpositive : 0 < m) :
    Fin code.right.length → Edge K (2 * m) :=
  fun row =>
    if hdistinct :
        endpointVertex degrees weights code hcode row 0 ≠
          endpointVertex degrees weights code hcode row 1 then
      { source := finCongr hvertices
          (endpointVertex degrees weights code hcode row 0)
        target := finCongr hvertices
          (endpointVertex degrees weights code hcode row 1)
        distinct := (finCongr hvertices).injective.ne hdistinct
        weight := weights.getD (code.right.get row).label 0 }
    else dummyZeroEdge hpositive

/-- A loop edge row receives weight zero. -/
theorem weightedGraphEdgesWithLoopZeros_weight_of_loop
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hpositive : 0 < m) (row : Fin code.right.length)
    (hloop : endpointVertex degrees weights code hcode row 0 =
      endpointVertex degrees weights code hcode row 1) :
    (weightedGraphEdgesWithLoopZeros degrees weights code hcode
      hvertices hpositive row).weight = 0 := by
  simp [weightedGraphEdgesWithLoopZeros, hloop, dummyZeroEdge]

/-- A non-loop edge keeps its weight. -/
theorem weightedGraphEdgesWithLoopZeros_weight_of_nonloop
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hpositive : 0 < m) (row : Fin code.right.length)
    (hnonloop : endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1) :
    (weightedGraphEdgesWithLoopZeros degrees weights code hcode
      hvertices hpositive row).weight =
        weights.getD (code.right.get row).label 0 := by
  simp [weightedGraphEdgesWithLoopZeros, hnonloop]

/-- For a non-loop row, the edge with loop placeholders is incident to a vertex exactly when the
    vertex is one of the row's two endpoints. -/
theorem weightedGraphEdgesWithLoopZeros_incident_iff_of_nonloop
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hpositive : 0 < m) (row : Fin code.right.length)
    (hnonloop : endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1)
    (vertex : Fin code.left.length) :
    (weightedGraphEdgesWithLoopZeros degrees weights code hcode
      hvertices hpositive row).Incident (finCongr hvertices vertex) ↔
        vertex = endpointVertex degrees weights code hcode row 0 ∨
          vertex = endpointVertex degrees weights code hcode row 1 := by
  simp only [weightedGraphEdgesWithLoopZeros, dite_eq_left hnonloop,
    Edge.Incident]
  exact or_congr (finCongr hvertices).injective.eq_iff
    (finCongr hvertices).injective.eq_iff

/-- The placeholder graph has the right incidence relation on every
selected row of a loop-avoiding assignment. -/
theorem weightedGraphEdgesWithLoopZeros_incident_iff_of_selected
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hpositive : 0 < m)
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection)
    (row : Fin code.right.length) (hselected : selection row = 1)
    (vertex : Fin code.left.length) :
    (weightedGraphEdgesWithLoopZeros degrees weights code hcode
      hvertices hpositive row).Incident (finCongr hvertices vertex) ↔
        vertex = endpointVertex degrees weights code hcode row 0 ∨
          vertex = endpointVertex degrees weights code hcode row 1 :=
  weightedGraphEdgesWithLoopZeros_incident_iff_of_nonloop degrees weights
    code hcode hvertices hpositive row (havoid row hselected) vertex

/-- On a selection that avoids loops, the one-hot condition agrees with
perfect matching in the graph containing zero-weight placeholders. -/
theorem leftOneHot_iff_perfectSelection_withLoopZeros
    {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (hpositive : 0 < m)
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection) :
    LeftOneHot code
        (selectionAssignment degrees weights code hcode selection) ↔
      IsPerfectSelection
        (weightedGraphEdgesWithLoopZeros degrees weights code hcode
          hvertices hpositive)
        (selectedRows code selection) :=
  leftOneHot_iff_perfectSelection_of_incident degrees weights code hcode
    (weightedGraphEdgesWithLoopZeros degrees weights code hcode
      hvertices hpositive)
    hvertices selection havoid
    (weightedGraphEdgesWithLoopZeros_incident_iff_of_selected degrees weights
      code hcode hvertices hpositive selection havoid)

end
end SymPlGH.Problem.Matching
