module

public import SymPlGH.Problem.PaperBOGraphCode
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomPlanarity

/-!
# Planarity of the public-to-local graph conversion

The one-matrix local code is the incidence subdivision of the public
plane multigraph. Its planarity proof is independent of the matrix.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Problem.GraphMatrix

/-- The costed public-to-local conversion preserves the plane promise. -/
theorem PlaneGraphInput.toLocalGraphCode_planar
    (input : PlaneGraphInput) :
    (PlaneGraphInput.toLocalGraphCode input).toPlanarHomMultiGraph.Planar := by
  let g := input.toPlanarHomMixedInput.val
  have hv : g.PlanarValid 1 0 := input.toPlanarHomMixedInput.property
  have hp : (g.toMultiGraph hv.1).Planar :=
    (PlanarHom.Complexity.MixedCode.planarValid_iff g hv.1).mp hv
  have heq : PlaneGraphInput.toLocalGraphCode input =
      MixedCode.toLocalCode g hv.1 := by
    rw [PlaneGraphInput.toLocalGraphCode,
      oneMatrixGraphQueryProgram_run]
    rfl
  rw [heq]
  exact MixedCode.toLocalCode_planar g hv.1 hp

end SymPlGH.GHStatement
