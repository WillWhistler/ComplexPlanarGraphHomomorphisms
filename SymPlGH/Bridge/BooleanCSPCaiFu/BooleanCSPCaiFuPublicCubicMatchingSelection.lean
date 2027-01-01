module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPublicCubicMatchingIncidence
public import SymPlGH.Bridge.MatchingOccurrencePerfectSelection
public import SymPlGH.Problem.Matching.MatchingSupportedLoopPartition
public import SymPlGH.Problem.Matching.MatchingUnitWeightGraph

/-!
# A supported perfect selection in the paid public cubic matching code

The selected rows are the source's literal edge occurrences. Even if an
unselected row were a loop, its zero placeholder would not affect the
selection. The public bipartite promise excludes loops globally.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Each nonloop public edge occurrence has exact rational unit weight
in the physical matching graph, including the zero-vertex case. -/
theorem caiFuXZZMatchingRawCode_nonloopWeight_one
    (input : CaiFuXZZCubicBipartitePlaneSource)
    {m : ℕ}
    (hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m)
    (row : Fin (caiFuXZZMatchingRawCode input).right.length)
    (hnoloop : endpointVertex [3] [(1 : ℚ)]
        (caiFuXZZMatchingRawCode input)
        (caiFuXZZMatchingRawCode_wellFormed input) row 0 ≠
      endpointVertex [3] [(1 : ℚ)]
        (caiFuXZZMatchingRawCode input)
        (caiFuXZZMatchingRawCode_wellFormed input) row 1) :
    (allMatchingGraphEdges [3] [(1 : ℚ)]
      (caiFuXZZMatchingRawCode input)
      (caiFuXZZMatchingRawCode_wellFormed input) hvertices row).weight = 1 := by
  let raw := caiFuXZZMatchingRawCode input
  have hlabel := rightRow_label_lt_weights_length
    [3] [(1 : ℚ)] raw (caiFuXZZMatchingRawCode_wellFormed input) row
  have hzeroLabel : (raw.right.get row).label = 0 := by
    simp only [List.length_singleton] at hlabel
    omega
  by_cases hzero : m = 0
  · simp only [allMatchingGraphEdges, dite_eq_left hzero,
      weightedGraphEdges]
    change [(1 : ℚ)][(raw.right.get row).label]?.getD 0 = 1
    rw [hzeroLabel]
    rfl
  · simp [allMatchingGraphEdges, hzero,
      weightedGraphEdgesWithLoopZeros, hnoloop]
    change [(1 : ℚ)][(raw.right.get row).label]?.getD 0 = 1
    rw [hzeroLabel]
    rfl

/-- Hall's source matching supplies an exact Pfaffian perfect selection
on the physical RawCode, preserving original edge-row positions. -/
theorem caiFuXZZMatchingRawCode_existsPerfectSelection
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    ∃ (m : ℕ)
      (hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m)
      (selected : Finset (Fin (caiFuXZZMatchingRawCode input).right.length)),
      IsPerfectSelection
        (allMatchingGraphEdges [3] [(1 : ℚ)]
          (caiFuXZZMatchingRawCode input)
          (caiFuXZZMatchingRawCode_wellFormed input) hvertices)
        selected ∧
      (∏ row ∈ selected,
        (allMatchingGraphEdges [3] [(1 : ℚ)]
          (caiFuXZZMatchingRawCode input)
          (caiFuXZZMatchingRawCode_wellFormed input)
          hvertices row).weight) ≠ 0 := by
  obtain ⟨m, hm⟩ := caiFuXZZCubicBipartitePlaneSource_evenVertices input
  let hvertices : (caiFuXZZMatchingRawCode input).left.length = 2 * m :=
    (caiFuXZZMatchingRawCode_leftLength input).trans hm
  obtain ⟨selected, hselected⟩ :=
    caiFuXZZMatchingIncidenceGraph_existsPerfectMatching input
  let raw := caiFuXZZMatchingRawCode input
  let H := caiFuXZZMatchingIncidenceGraph input
  let edges := allMatchingGraphEdges [3] [(1 : ℚ)] raw
    (caiFuXZZMatchingRawCode_wellFormed input) hvertices
  refine ⟨m, hvertices, selected, ?_, ?_⟩
  apply matchingPerfectSelection_of_multigraph H selected hselected
    (finCongr hvertices) edges
  · intro row hrow
    have hnoloop : endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 0 ≠
      endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 1 := by
      exact hselected.no_loop H selected row hrow
    exact (allMatchingGraphEdges_endpoints_of_nonloop
      [3] [(1 : ℚ)] raw (caiFuXZZMatchingRawCode_wellFormed input)
      hvertices row hnoloop).1
  · intro row hrow
    have hnoloop : endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 0 ≠
      endpointVertex [3] [(1 : ℚ)] raw
        (caiFuXZZMatchingRawCode_wellFormed input) row 1 := by
      exact hselected.no_loop H selected row hrow
    exact (allMatchingGraphEdges_endpoints_of_nonloop
      [3] [(1 : ℚ)] raw (caiFuXZZMatchingRawCode_wellFormed input)
      hvertices row hnoloop).2
  · have hweight : ∀ row ∈ selected,
        (allMatchingGraphEdges [3] [(1 : ℚ)] raw
          (caiFuXZZMatchingRawCode_wellFormed input)
          hvertices row).weight = 1 := by
      intro row hrow
      have hnoloop : endpointVertex [3] [(1 : ℚ)] raw
          (caiFuXZZMatchingRawCode_wellFormed input) row 0 ≠
        endpointVertex [3] [(1 : ℚ)] raw
          (caiFuXZZMatchingRawCode_wellFormed input) row 1 :=
        hselected.no_loop H selected row hrow
      exact caiFuXZZMatchingRawCode_nonloopWeight_one
        input hvertices row hnoloop
    have hprod :
        (∏ row ∈ selected,
          (allMatchingGraphEdges [3] [(1 : ℚ)] raw
            (caiFuXZZMatchingRawCode_wellFormed input)
            hvertices row).weight) = 1 := by
      apply Finset.prod_eq_one
      intro row hrow
      exact hweight row hrow
    rw [hprod]
    exact one_ne_zero

end SymPlGH.Bridge
