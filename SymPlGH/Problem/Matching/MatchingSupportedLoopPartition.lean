module

public import SymPlGH.Problem.Matching.MatchingLoopPartition
public import SymPlGH.Algorithm.Pfaffian.MatchingSupportedOrientation

/-!
# Contributing matching terms of an actual Holant code

The Pfaffian graph uses zero-weight non-loop placeholders for loop rows.
Every perfect selection with nonzero weight avoids those rows, so its
endpoints agree with the actual graph encoded by the Holant code. The
supported sign equations therefore suffice for the actual Holant value.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical symmDiff

noncomputable section

/-- A nonzero-weight selected edge row cannot be an original loop. -/
theorem supportedSelection_row_nonloop
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (selected : Finset (Fin code.right.length))
    (hweight : (∏ row ∈ selected,
      (allMatchingGraphEdges degrees weights code hcode hvertices row).weight) ≠ 0)
    (row : Fin code.right.length) (hrow : row ∈ selected) :
    endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1 := by
  by_cases hzero : m = 0
  · exact noLoops_of_zero_halfOrder degrees weights code hcode
      hvertices hzero row
  · intro hloop
    have hrowZero :
        (allMatchingGraphEdges degrees weights code hcode hvertices row).weight = 0 := by
      simp only [allMatchingGraphEdges, dite_eq_right hzero]
      exact weightedGraphEdgesWithLoopZeros_weight_of_loop
        degrees weights code hcode hvertices (by omega) row hloop
    exact hweight (Finset.prod_eq_zero hrow hrowZero)

/-- At a non-loop row, the Pfaffian graph's endpoints are exactly the
two actual left vertex rows of the code. -/
theorem allMatchingGraphEdges_endpoints_of_nonloop
    {K : Type} [Field K] {m : ℕ}
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (row : Fin code.right.length)
    (hnonloop : endpointVertex degrees weights code hcode row 0 ≠
      endpointVertex degrees weights code hcode row 1) :
    (allMatchingGraphEdges degrees weights code hcode hvertices row).source =
        finCongr hvertices (endpointVertex degrees weights code hcode row 0) ∧
      (allMatchingGraphEdges degrees weights code hcode hvertices row).target =
        finCongr hvertices (endpointVertex degrees weights code hcode row 1) := by
  by_cases hzero : m = 0
  · simp [allMatchingGraphEdges, hzero, weightedGraphEdges]
  · simp [allMatchingGraphEdges, hzero,
      weightedGraphEdgesWithLoopZeros, hnonloop]

end
end SymPlGH.Problem.Matching
