module

public import SymPlGH.Problem.Matching.MatchingSupportedLoopPartition
public import SymPlGH.Algorithm.Pfaffian.MatchingAlternatingCyclePairs
/-!
# Alternating cycles of contributing Holant matchings

The even-order Pfaffian graph retains the original right-row labels but
replaces loop rows by zero-weight placeholder edges. A contributing
matching cannot select a placeholder. Hence every labelled edge in the
symmetric difference of two contributing matchings, and every edge of
each geometric alternating cycle, has its original non-loop endpoints.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical symmDiff

noncomputable section

variable {K : Type} [Field K] {m : ℕ}
variable (degrees : List ℕ) (weights : List K) (code : RawCode)
variable (hcode : code.WellFormed (palette degrees weights))
variable (hvertices : code.left.length = 2 * m)
variable (first second : Finset (Fin code.right.length))
variable (hfirst : IsPerfectSelection
  (allMatchingGraphEdges degrees weights code hcode hvertices) first)
variable (hsecond : IsPerfectSelection
  (allMatchingGraphEdges degrees weights code hcode hvertices) second)
variable (hweightFirst :
  (∏ row ∈ first,
    (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
variable (hweightSecond :
  (∏ row ∈ second,
    (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)

include hweightFirst hweightSecond

/-- A difference edge of two contributing perfect selections is an
original non-loop right row. -/
theorem supportedDifference_row_nonloop
    (row : Fin code.right.length) (hrow : row ∈ first ∆ second) :
    endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1 := by
  rcases Finset.mem_symmDiff.mp hrow with
    ⟨hfirstRow, _⟩ | ⟨hsecondRow, _⟩
  · exact supportedSelection_row_nonloop degrees weights code hcode
      hvertices first hweightFirst row hfirstRow
  · exact supportedSelection_row_nonloop degrees weights code hcode
      hvertices second hweightSecond row hsecondRow

/-- The endpoints of a difference edge are the endpoints in the
original Holant code, in its right-port order. -/
theorem supportedDifference_row_endpoints
    (row : Fin code.right.length) (hrow : row ∈ first ∆ second) :
    (allMatchingGraphEdges degrees weights code hcode hvertices row).source =
        finCongr hvertices (endpointVertex degrees weights code hcode row 0) ∧
      (allMatchingGraphEdges degrees weights code hcode hvertices row).target =
        finCongr hvertices (endpointVertex degrees weights code hcode row 1) :=
  allMatchingGraphEdges_endpoints_of_nonloop degrees weights code hcode
    hvertices row
    (supportedDifference_row_nonloop degrees weights code hcode
      hvertices first second hweightFirst hweightSecond
      row hrow)

/-- The successor of each position in an ordered alternating factor
crosses its actual right row between the corresponding left rows of
the Holant code. -/
theorem supportedAlternatingFactor_next_actualVertex
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond).cycleFactorsFinset)
    (state witness : {state : Fin (2 * m) × Bool //
      DiffersAt
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond state.1})
    (hmem : witness ∈ alternatingFactorList
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond cycle state) :
    let row := alternatingEdge
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond witness.val
    (List.next (alternatingFactorList
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond cycle state) witness hmem).val.1 =
      if witness.val.1 =
          finCongr hvertices
            (endpointVertex degrees weights code hcode row 0) then
        finCongr hvertices
          (endpointVertex degrees weights code hcode row 1)
      else
        finCongr hvertices
          (endpointVertex degrees weights code hcode row 0) := by
  dsimp only
  have hrow : alternatingEdge
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond witness.val ∈ first ∆ second :=
    alternatingFactorList_edge_mem_symmDiff
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond cycle state witness hmem
  obtain ⟨hsource, htarget⟩ :=
    supportedDifference_row_endpoints degrees weights code hcode
      hvertices first second hweightFirst hweightSecond
      _ hrow
  rw [alternatingFactorList_next_vertex
    (allMatchingGraphEdges degrees weights code hcode hvertices)
    first second hfirst hsecond cycle hcycle state witness hmem]
  simp only [Edge.otherEndpoint, hsource, htarget]

/-- An ordered alternating step is the crossing of one actual
right-row flag pair in the certified rotation system. The chosen flag
marks its initial vertex; swapping that flag marks its successor. -/
theorem supportedAlternatingFactor_next_flagPair
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond state.1})
    (hcycle : cycle ∈
      (alternatingDifferenceStep
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond).cycleFactorsFinset)
    (state witness : {state : Fin (2 * m) × Bool //
      DiffersAt
        (allMatchingGraphEdges degrees weights code hcode hvertices)
        first second hfirst hsecond state.1})
    (hmem : witness ∈ alternatingFactorList
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond cycle state) :
    let row := alternatingEdge
      (allMatchingGraphEdges degrees weights code hcode hvertices)
      first second hfirst hsecond witness.val
    ∃ flag : Fin 2,
      witness.val.1 =
          finCongr hvertices
            (endpointVertex degrees weights code hcode row flag) ∧
        (List.next (alternatingFactorList
          (allMatchingGraphEdges degrees weights code hcode hvertices)
          first second hfirst hsecond cycle state) witness hmem).val.1 =
          finCongr hvertices
            (endpointVertex degrees weights code hcode row
              (Equiv.swap 0 1 flag)) := by
  dsimp only
  let graphEdges := allMatchingGraphEdges degrees weights code hcode hvertices
  let row := alternatingEdge graphEdges first second hfirst hsecond witness.val
  have hrow : row ∈ first ∆ second :=
    alternatingFactorList_edge_mem_symmDiff graphEdges
      first second hfirst hsecond cycle state witness hmem
  obtain ⟨hsource, htarget⟩ :=
    supportedDifference_row_endpoints degrees weights code hcode
      hvertices first second hweightFirst hweightSecond row hrow
  have hinc : (graphEdges row).Incident witness.val.1 :=
    alternatingEdge_incident_start graphEdges first second
      hfirst hsecond witness.val
  have hnext := supportedAlternatingFactor_next_actualVertex
    degrees weights code hcode hvertices first second hfirst hsecond
    hweightFirst hweightSecond cycle hcycle state witness hmem
  dsimp only at hnext
  dsimp only [graphEdges, row] at hsource htarget hinc hnext ⊢
  rcases hinc with hsrc | htgt
  · refine ⟨0, ?_, ?_⟩
    · rw [hsource] at hsrc
      exact hsrc
    · rw [hsource] at hsrc
      rw [hsrc] at hnext
      simpa only [ite_true, Equiv.swap_apply_left] using hnext
  · refine ⟨1, ?_, ?_⟩
    · rw [htarget] at htgt
      exact htgt
    · have hne : witness.val.1 ≠
          finCongr hvertices
            (endpointVertex degrees weights code hcode row 0) := by
        rw [htgt, ← hsource]
        exact (graphEdges row).distinct.symm
      rw [ite_eq_right hne] at hnext
      simpa only [Equiv.swap_apply_right] using hnext

end
end SymPlGH.Problem.Matching
