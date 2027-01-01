module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafUnpinnedWeightedFiniteQuery
/-!
# Absorbing degree powers into graph edges

Each edge occurrence contributes one factor at each endpoint. A loop
contributes two factors at its vertex. Thus vertex weights of the form
`W(state) ^ degree` are exactly represented by scaling each edge entry
by its two endpoint factors. Isolated declared vertices contribute one.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Degree-dependent vertex weights in a public checked graph code. -/
noncomputable def degreeWeightedGraphValue
    {R : Type*} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (D : ℕ → Fin d → R)
    (source : Code) : R :=
  ∑ assignment : Fin source.val.variableCount → Fin d,
    edgeWeight M (edgesOfCode source) assignment *
      ∏ vertex : Fin source.val.variableCount,
        D (twoStateVertexDegree (edgesOfCode source) vertex)
          (assignment vertex)

end SymPlGH.Problem.GraphMatrix
