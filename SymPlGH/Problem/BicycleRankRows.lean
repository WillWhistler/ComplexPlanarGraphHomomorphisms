module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphBicycleSpace
public import SymPlGH.Problem.Graph.GraphEncodingSize
public import SymPlGH.Complexity.Structured.BooleanAlternatingPivot

/-!
# A row-major Laplacian for public planar GH graphs

The source graph code has a unary vertex count and one entry per labelled
edge occurrence. Its mod-two incidence product is printed here as a square
Boolean row list. Theorems identify every row and cell and bound the encoded
output size. The polynomial-time row writer and rank machine are separate
obligations.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

/-- The multigraph of a public plane graph input. -/
def publicFiniteGraph (input : PlaneGraphInput) :
    MultiGraph (Fin input.val.vertices)
      (Fin input.val.edges.length) :=
  input.val.toGraph (Classical.choose input.property)

/-- The actual incidence-product matrix over `ZMod 2`. -/
def publicLaplacianMatrix (input : PlaneGraphInput) :
    Matrix (Fin input.val.vertices) (Fin input.val.vertices)
      (ZMod 2) :=
  let G := publicFiniteGraph input
  endpointIncidence G.src G.dst *
    (endpointIncidence G.src G.dst).transpose

/-- The Boolean row-major matrix corresponding to the field matrix. -/
def publicLaplacianRows (input : PlaneGraphInput) : BooleanMatrix :=
  booleanMatrixOfFn (fun i j =>
    decide (publicLaplacianMatrix input i j = 1))

/-- The Laplacian has one row per vertex. -/
@[simp] theorem publicLaplacianRows_length
    (input : PlaneGraphInput) :
    (publicLaplacianRows input).length = input.val.vertices := by
  simp [publicLaplacianRows, booleanMatrixOfFn]

/-- Every Laplacian row has one entry per vertex. -/
@[simp] theorem publicLaplacianRows_row_length
    (input : PlaneGraphInput)
    (i : Fin input.val.vertices) :
    (publicLaplacianRows input)[i.val].length =
      input.val.vertices := by
  simp [publicLaplacianRows, booleanMatrixOfFn]

end
end SymPlGH.GHStatement
