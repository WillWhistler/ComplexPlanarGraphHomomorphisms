module

public import SymPlGH.Problem.Planar.PlanarThreeColouringHuntWeakCrossoverCode
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumJoin
public import SymPlGH.Source.Map.MapFiniteCornerJoinRotationCut
public import Mathlib.Tactic

/-!
# A marked lower-triangular cell from Hunt's crossover

An unmarked cell is Hunt's 64-dart weak crossover. A marked cell adds
one two-dart edge from the west terminal `x` to the north terminal
`y`. Since those terminals are consecutive on the outer face, the
marked 66-dart cell remains plane. The two physical joins are at
predecessor corners `(4,64)` and `(6,65)`.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- A single edge, whose darts are its distinct endpoint vertices. -/
def huntMarkedEdgeCode : MapCode where
  dartCount := 2
  rotation := ![0, 1]
  pairing := ![1, 0]

/-- The marked edge map is plane. -/
theorem huntMarkedEdgeCode_isPlane : huntMarkedEdgeCode.IsPlane := by
  decide

/-- The marking edge as a planar input. -/
def huntMarkedEdgeInput : PlanarPottsInput :=
  ⟨huntMarkedEdgeCode, huntMarkedEdgeCode_isPlane⟩

/-- The first vertex join attaches the new edge to Hunt's west port. -/
def huntMarkedFirstInput : PlanarPottsInput :=
  joinDisjointPlanarPottsInput huntWeakCrossoverInput
    huntMarkedEdgeInput (4 : Fin 64) (0 : Fin 2)

/-- The map code of the first stage of the marked cell. -/
def huntMarkedFirstCode : MapCode := huntMarkedFirstInput.val

/-- The first marked code has 66 darts. -/
theorem huntMarkedFirstCode_dartCount :
    huntMarkedFirstCode.dartCount = 66 := rfl

theorem huntMarkedFirst_yRotation :
    huntMarkedFirstCode.rotation (6 : Fin 66) = (10 : Fin 66) := by
  rfl

theorem huntMarkedFirst_edgeRotation :
    huntMarkedFirstCode.rotation (65 : Fin 66) = (65 : Fin 66) := by
  rfl

/-- The north port and unused edge endpoint lie on one actual face
after the west attachment. -/
theorem huntMarkedFirst_y_edge_sameFace :
    (huntMarkedFirstCode.facePermutation
      huntMarkedFirstInput.property.1).SameCycle
      (10 : Fin 66) (65 : Fin 66) := by
  apply huntMarkedFirstCode.sameFace_of_faceRotation_iterate
    huntMarkedFirstInput.property.1 7
  rfl

private def HuntMarkedFirst_yVertex (dart : Fin 66) : Prop :=
  dart.val = 6 ∨ dart.val = 8 ∨ dart.val = 10

private theorem huntMarkedFirst_yVertex_rotation (dart : Fin 66) :
    HuntMarkedFirst_yVertex (huntMarkedFirstCode.rotation dart) ↔
      HuntMarkedFirst_yVertex dart := by
  fin_cases dart <;> simp only [HuntMarkedFirst_yVertex] <;> decide

private def huntMarkedFirstFixed : FixedDartMap 66 :=
  ⟨huntMarkedFirstCode, huntMarkedFirstCode_dartCount⟩

/-- The unused endpoint of the edge is still a different vertex from
the north terminal after its west endpoint has attached. -/
theorem huntMarkedFirst_y_edge_notSameVertex :
    ¬(huntMarkedFirstCode.rotationPermutation
      huntMarkedFirstInput.property.1).SameCycle
      (6 : Fin 66) (65 : Fin 66) := by
  exact huntMarkedFirstFixed.notSameVertex_of_rotation_predicate
    huntMarkedFirstInput.property.1
    HuntMarkedFirst_yVertex
    huntMarkedFirst_yVertex_rotation
    (6 : Fin 66) (65 : Fin 66)
    (Or.inl rfl)
    (by simp [HuntMarkedFirst_yVertex])

/-- The marked cell is a genuine plane map with one added edge. -/
def huntMarkedCellInput : PlanarPottsInput :=
  ⟨huntMarkedFirstCode.joinVertexCorners (6 : Fin 66) (65 : Fin 66),
    huntMarkedFirstCode.joinVertexCorners_isPlane
      huntMarkedFirstInput.property (6 : Fin 66) (65 : Fin 66)
      huntMarkedFirst_y_edge_notSameVertex
      (by simpa only [huntMarkedFirst_yRotation,
        huntMarkedFirst_edgeRotation] using
          huntMarkedFirst_y_edge_sameFace)⟩

/-- The map code of the marked Hunt cell. -/
def huntMarkedCellCode : MapCode := huntMarkedCellInput.val

/-- The marked Hunt cell is plane. -/
theorem huntMarkedCellCode_isPlane : huntMarkedCellCode.IsPlane :=
  huntMarkedCellInput.property

/-- Exterior terminal ports in clockwise order W,N,E,S. -/
def huntMarkedCellPort : Fin 4 → Fin 66 := ![64, 10, 18, 22]

/-- Printed predecessor corners for the marked cell's W,N,E,S ports. -/
def huntMarkedCellPortCorner : Fin 4 → Fin 66 := ![4, 65, 20, 26]

/-- Rotation sends each port corner of the marked cell to its port. -/
theorem huntMarkedCellPortCorner_target (index : Fin 4) :
    huntMarkedCellCode.rotation (huntMarkedCellPortCorner index) =
      huntMarkedCellPort index := by
  fin_cases index <;> rfl

/-- Printed predecessor corners for the unmarked 64-dart cell. -/
def huntUnmarkedCellPortCorner : Fin 4 → Fin 64 := ![4, 6, 20, 26]

/-- Rotation sends each port corner of the unmarked cell to its port. -/
theorem huntUnmarkedCellPortCorner_target (index : Fin 4) :
    huntWeakCrossoverCode.rotation
      (huntUnmarkedCellPortCorner index) =
        huntWeakCrossoverPort index := by
  fin_cases index <;> rfl

end SymPlGH.Problem
