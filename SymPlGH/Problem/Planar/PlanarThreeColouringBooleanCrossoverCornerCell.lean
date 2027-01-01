module

public import SymPlGH.Problem.Planar.PlanarThreeColouringFacePairDuplicatorColour
public import SymPlGH.Problem.Planar.PlanarPottsTriangleAtEdgeColouring

/-!
# A four-socket corner cell for the physical Boolean crossing

Add a triangle at the first rim edge of the six-rim pair wheel. The
new vertex carries the third colour. The outer face has sockets in the
order white, gray, black, gray, black, gray, black. Four sockets can
therefore identify two neighbouring converter frame pairs while a
fresh ordered gray/black pair remains on the outer face.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- The corner cell: a triangle attached at an edge of the face-pair duplicator. -/
def booleanCrossCornerInput : PlanarPottsInput :=
  triangleAtEdgePlanarPottsInput facePairDuplicatorInput
    (1 : Fin 24) (11 : Fin 24) (by decide) (by
      change (11 : Fin 24) ≠ (1 : Fin 24)
      decide)

/-- The map code of the corner cell. -/
def booleanCrossCornerCode : MapCode :=
  triangleAtEdgeMapCode facePairDuplicatorCode
    (1 : Fin 24) (11 : Fin 24)

/-- The Boolean crossover corner cell is plane. -/
theorem booleanCrossCornerCode_isPlane : booleanCrossCornerCode.IsPlane := by
  exact booleanCrossCornerInput.property

end SymPlGH.Problem
