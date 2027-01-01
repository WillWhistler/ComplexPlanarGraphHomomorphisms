module

public import SymPlGH.Problem.BicycleRankRows
public import SymPlGH.Algorithm.Pfaffian.BooleanGramFieldSemantics

/-!
# The public GH Laplacian as a Boolean Gram matrix

The row-major endpoint-incidence matrix has one row per public vertex and
one column per labelled edge occurrence. Taking its Boolean Gram matrix
produces the public mod-two Laplacian, including loops and parallel edges.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

/-- The endpoint-incidence rows of a public plane graph. -/
def publicIncidenceRows (input : PlaneGraphInput) : BooleanMatrix :=
  List.ofFn fun vertex : Fin input.val.vertices =>
    List.ofFn fun edge : Fin input.val.edges.length =>
      booleanEndpointIncidence
        (publicFiniteGraph input).src
        (publicFiniteGraph input).dst vertex edge

/-- There is one incidence row per vertex. -/
@[simp] theorem publicIncidenceRows_length
    (input : PlaneGraphInput) :
    (publicIncidenceRows input).length = input.val.vertices := by
  simp [publicIncidenceRows]

/-- Every incidence row has one entry per edge. -/
@[simp] theorem publicIncidenceRows_row_length
    (input : PlaneGraphInput)
    (vertex : Fin input.val.vertices) :
    (publicIncidenceRows input)[vertex.val].length =
      input.val.edges.length := by
  simp [publicIncidenceRows]

end
end SymPlGH.GHStatement
