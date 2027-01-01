module

public import SymPlGH.Problem.Matching.MatchingIncidence
public import SymPlGH.Algorithm.Pfaffian.MatchingNormalization

/-!
# The graph represented by a matching-palette Holant code

The left rows are graph vertices and the right rows are individually
labelled graph edges. The graph may have parallel edges and zero weights.
The Pfaffian edge type requires loopless graphs and an even number of
vertices, so those conditions are explicit here.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Turn each right row into a labelled oriented graph edge. The order of
the two right ports supplies an arbitrary orientation. -/
def weightedGraphEdges {K : Type} [CommSemiring K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hnoloops : NoLoops degrees weights code hcode)
    (hvertices : code.left.length = 2 * m) :
    Fin code.right.length → Edge K (2 * m) :=
  fun row =>
    { source := finCongr hvertices
        (endpointVertex degrees weights code hcode row 0)
      target := finCongr hvertices
        (endpointVertex degrees weights code hcode row 1)
      distinct := (finCongr hvertices).injective.ne (hnoloops row)
      weight := weights.getD (code.right.get row).label 0 }

/-- The graph edge of a right row is incident to a vertex exactly when the vertex is one of the two
    endpoint vertices of that row. -/
theorem weightedGraphEdges_incident_iff {K : Type} [CommSemiring K]
    {m : ℕ} (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hnoloops : NoLoops degrees weights code hcode)
    (hvertices : code.left.length = 2 * m)
    (row : Fin code.right.length) (vertex : Fin code.left.length) :
    (weightedGraphEdges degrees weights code hcode hnoloops hvertices row).Incident
      (finCongr hvertices vertex) ↔
        vertex = endpointVertex degrees weights code hcode row 0 ∨
          vertex = endpointVertex degrees weights code hcode row 1 := by
  simp only [Edge.Incident, weightedGraphEdges]
  exact or_congr (finCongr hvertices).injective.eq_iff
    (finCongr hvertices).injective.eq_iff

/-- The edge rows chosen by a Boolean selection. -/
def selectedRows (code : RawCode)
    (selection : Fin code.right.length → Fin 2) :
    Finset (Fin code.right.length) :=
  Finset.univ.filter (fun row => selection row = 1)

/-- A right row is selected exactly when the selection gives it `1`. -/
@[simp] theorem mem_selectedRows (code : RawCode)
    (selection : Fin code.right.length → Fin 2)
    (row : Fin code.right.length) :
    row ∈ selectedRows code selection ↔ selection row = 1 := by
  simp [selectedRows]

/-- One-hot Holant assignments are precisely perfect selections in the
weighted labelled graph extracted from the code. -/
theorem leftOneHot_iff_perfectSelection_of_incident
    {K : Type} [CommSemiring K]
    {m : ℕ} (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (edges : Fin code.right.length → Edge K (2 * m))
    (hvertices : code.left.length = 2 * m)
    (selection : Fin code.right.length → Fin 2)
    (havoid : AvoidsLoops degrees weights code hcode selection)
    (hincidenceLaw : ∀ row : Fin code.right.length,
      selection row = 1 → ∀ vertex : Fin code.left.length,
        (edges row).Incident (finCongr hvertices vertex) ↔
          vertex = endpointVertex degrees weights code hcode row 0 ∨
            vertex = endpointVertex degrees weights code hcode row 1) :
    LeftOneHot code
        (selectionAssignment degrees weights code hcode selection) ↔
      IsPerfectSelection edges (selectedRows code selection) := by
  rw [leftOneHot_iff_uniqueIncidentRows_of_avoidsLoops degrees weights code
    hcode selection havoid]
  constructor
  · intro hperfect vertex
    let leftVertex := (finCongr hvertices).symm vertex
    obtain ⟨row, ⟨hselected, hincident⟩, hunique⟩ :=
      hperfect leftVertex
    have hvertex : finCongr hvertices leftVertex = vertex := by
      simp [leftVertex]
    refine ⟨⟨row, (mem_selectedRows code selection row).mpr hselected⟩,
      ?_, ?_⟩
    · rw [← hvertex]
      exact (hincidenceLaw row hselected leftVertex).mpr hincident
    · intro other hother
      apply Subtype.ext
      have hotherIncident :
          leftVertex = endpointVertex degrees weights code hcode other.val 0 ∨
            leftVertex = endpointVertex degrees weights code hcode other.val 1 := by
        apply (hincidenceLaw other.val
          ((mem_selectedRows code selection other.val).mp other.property)
          leftVertex).mp
        simpa [hvertex] using hother
      exact hunique other.val
        ⟨(mem_selectedRows code selection other.val).mp other.property,
          hotherIncident⟩
  · intro hperfect vertex
    let graphVertex := finCongr hvertices vertex
    obtain ⟨row, hincident, hunique⟩ := hperfect graphVertex
    refine ⟨row.val, ?_, ?_⟩
    · constructor
      · exact (mem_selectedRows code selection row.val).mp row.property
      · exact (hincidenceLaw row.val
          ((mem_selectedRows code selection row.val).mp row.property)
          vertex).mp hincident
    · intro other ⟨hselected, hotherIncident⟩
      let otherEdge : {edge : Fin code.right.length //
          edge ∈ selectedRows code selection} :=
        ⟨other, (mem_selectedRows code selection other).mpr hselected⟩
      have hotherGraph :
          (edges otherEdge.val).Incident graphVertex :=
        (hincidenceLaw other hselected vertex).mpr hotherIncident
      exact congrArg Subtype.val (hunique otherEdge hotherGraph)

/-- One-hot Holant assignments are precisely perfect selections in the
weighted labelled graph extracted from a loopless code. -/
theorem leftOneHot_iff_perfectSelection {K : Type} [CommSemiring K]
    {m : ℕ} (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hnoloops : NoLoops degrees weights code hcode)
    (hvertices : code.left.length = 2 * m)
    (selection : Fin code.right.length → Fin 2) :
    LeftOneHot code
        (selectionAssignment degrees weights code hcode selection) ↔
      IsPerfectSelection
        (weightedGraphEdges degrees weights code hcode hnoloops hvertices)
        (selectedRows code selection) :=
  leftOneHot_iff_perfectSelection_of_incident degrees weights code hcode
    (weightedGraphEdges degrees weights code hcode hnoloops hvertices)
    hvertices selection (fun row _ => hnoloops row)
    (fun row _ vertex =>
      weightedGraphEdges_incident_iff degrees weights code hcode hnoloops
        hvertices row vertex)

end
end SymPlGH.Problem.Matching
