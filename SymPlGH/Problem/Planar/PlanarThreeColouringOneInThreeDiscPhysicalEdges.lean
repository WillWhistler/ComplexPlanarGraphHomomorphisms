module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeDiscVertexBlocks
public import SymPlGH.Diagram.CodeOrientedSubstitutionPhysicalEdges

/-!
# Physical edge classification in one inserted clause disc

The complete output pairing predicate implies the inequality at
every untouched host edge, every internal cell edge, and each actual
rewired host-cell edge. Conversely, these groups exhaust the output
pairing when every selected host port has a far endpoint at a
surviving vertex.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Diagram

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)
    (hdegree : presentation.arity clause = 3)

private theorem portFlag_transport
    (shape : ShapeCode) {first second : Fin shape.vertexCount}
    (hvertex : first = second)
    (port : Fin (shape.arity first)) :
    shape.portFlag first port =
      shape.portFlag second
        (Fin.cast (congrArg shape.arity hvertex) port) := by
  cases hvertex
  rfl

private theorem discInterface
    (hdegree : presentation.arity clause = 3) :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

/-! The converse edge check first classifies one output port by its
source endpoint. The two helper statements retain the exact output
port and do not assume a common boundary vertex for the three legs. -/

end SymPlGH.Problem
