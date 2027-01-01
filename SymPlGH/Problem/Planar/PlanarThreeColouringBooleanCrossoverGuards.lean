module

public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanCrossoverCornerSW
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeInput
public import SymPlGH.Problem.Planar.PlanarPottsTwoCornerEdgeCode
public import SymPlGH.Source.Map.MapFaceCycleIterate
public import SymPlGH.Source.Map.MapFacePathCertificate

/-!
# The two physical white guards of the Boolean crossing

The horizontal inside values touch two distinct six-dart faces with
white vertices of the northeast and southwest corner cells. Adding
one edge in each face excludes the white value on both halves of the
horizontal crossing. The edges leave the four-port exterior untouched.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- The face walk of the west guard. -/
def booleanCrossWestGuardFaceWalk : Fin 6 → Fin 736 := ![
  120, 127, 733, 588, 579, 6]

set_option maxHeartbeats 600000 in
/-- The west guard face walk follows the face rotation. -/
theorem booleanCrossWestGuardFaceWalk_step (index : Fin 6) :
    booleanCrossFourCornerCode.faceRotation
      (booleanCrossWestGuardFaceWalk index) =
        booleanCrossWestGuardFaceWalk (index + 1) := by
  fin_cases index <;> rfl

/-- The west horizontal centre can reach the southwest white corner
through a single face. -/
theorem booleanCrossWestGuard_sameFace :
    (booleanCrossFourCornerCode.facePermutation
      booleanCrossFourCornerCode_isPlane.1).SameCycle
        (booleanCrossFourCornerCode.rotation
          (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount))
        (booleanCrossFourCornerCode.rotation
          (⟨126, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount)) := by
  have hstart : booleanCrossFourCornerCode.rotation
      (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨120, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by rfl
  have hfinish : booleanCrossFourCornerCode.rotation
      (⟨126, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨733, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by rfl
  have hstep0 : booleanCrossFourCornerCode.faceRotation
      (⟨120, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨127, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by
    exact booleanCrossWestGuardFaceWalk_step (0 : Fin 6)
  have hstep1 : booleanCrossFourCornerCode.faceRotation
      (⟨127, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) =
        (⟨733, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) := by
    exact booleanCrossWestGuardFaceWalk_step (1 : Fin 6)
  apply booleanCrossFourCornerCode.sameFace_of_faceRotation_iterate
    booleanCrossFourCornerCode_isPlane.1 2
  change booleanCrossFourCornerCode.faceRotation
    (booleanCrossFourCornerCode.faceRotation
      (booleanCrossFourCornerCode.rotation ⟨7, by decide⟩)) =
      booleanCrossFourCornerCode.rotation ⟨126, by decide⟩
  rw [hstart, hstep0, hstep1, hfinish]

/-- The two west guard corners are distinct. -/
theorem booleanCrossWestGuard_distinct :
    (⟨7, by decide⟩ : Fin booleanCrossFourCornerCode.dartCount) ≠
      ⟨126, by decide⟩ := by decide

/-- The four-corner map with the west guard edge added. -/
def booleanCrossWestGuardInput : PlanarPottsInput :=
  twoCornerPlanarPottsInput
    ⟨booleanCrossFourCornerCode, booleanCrossFourCornerCode_isPlane⟩
      ⟨7, by decide⟩ ⟨126, by decide⟩
        booleanCrossWestGuard_distinct
        booleanCrossWestGuard_sameFace

/-- The map code with the west guard edge added. -/
def booleanCrossWestGuardCode : MapCode :=
  twoCornerEdgeMapCode booleanCrossFourCornerCode
    ⟨7, by decide⟩ ⟨126, by decide⟩

/-- The map with the west guard is plane. -/
theorem booleanCrossWestGuardCode_isPlane :
    booleanCrossWestGuardCode.IsPlane :=
  booleanCrossWestGuardInput.property

/-- The east centre and northeast white corner retain their six-dart
face after inserting the west guard edge. -/
def booleanCrossEastGuardAfterWestFaceWalk : Fin 6 → Fin 738 := ![
  424, 431, 677, 284, 275, 2]

set_option maxHeartbeats 2700000 in
/-- After the west guard, the east guard face walk follows the face rotation. -/
theorem booleanCrossEastGuardAfterWestFaceWalk_step (index : Fin 6) :
    booleanCrossWestGuardCode.faceRotation
      (booleanCrossEastGuardAfterWestFaceWalk index) =
        booleanCrossEastGuardAfterWestFaceWalk (index + 1) := by
  fin_cases index <;> rfl

set_option maxHeartbeats 300000 in
/-- After the west guard, the east guard corners lie on a common face. -/
theorem booleanCrossEastGuard_sameFace_afterWest :
    (booleanCrossWestGuardCode.facePermutation
      booleanCrossWestGuardCode_isPlane.1).SameCycle
        (booleanCrossWestGuardCode.rotation
          (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount))
        (booleanCrossWestGuardCode.rotation
          (⟨430, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount)) := by
  have hstart : booleanCrossWestGuardCode.rotation
      (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨424, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by rfl
  have hfinish : booleanCrossWestGuardCode.rotation
      (⟨430, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨677, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by rfl
  have hstep0 : booleanCrossWestGuardCode.faceRotation
      (⟨424, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨431, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by
    exact booleanCrossEastGuardAfterWestFaceWalk_step (0 : Fin 6)
  have hstep1 : booleanCrossWestGuardCode.faceRotation
      (⟨431, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) =
        (⟨677, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) := by
    exact booleanCrossEastGuardAfterWestFaceWalk_step (1 : Fin 6)
  apply booleanCrossWestGuardCode.sameFace_of_faceRotation_iterate
    booleanCrossWestGuardCode_isPlane.1 2
  change booleanCrossWestGuardCode.faceRotation
    (booleanCrossWestGuardCode.faceRotation
      (booleanCrossWestGuardCode.rotation ⟨3, by decide⟩)) =
      booleanCrossWestGuardCode.rotation ⟨430, by decide⟩
  rw [hstart, hstep0, hstep1, hfinish]

/-- The two east guard corners are distinct. -/
theorem booleanCrossEastGuard_distinct :
    (⟨3, by decide⟩ : Fin booleanCrossWestGuardCode.dartCount) ≠
      ⟨430, by decide⟩ := by decide

/-- The map with both guard edges added. -/
def booleanCrossGuardedInput : PlanarPottsInput :=
  twoCornerPlanarPottsInput
    ⟨booleanCrossWestGuardCode, booleanCrossWestGuardCode_isPlane⟩
      ⟨3, by decide⟩ ⟨430, by decide⟩
        booleanCrossEastGuard_distinct
        booleanCrossEastGuard_sameFace_afterWest

/-- The map code with both guard edges added. -/
def booleanCrossGuardedCode : MapCode :=
  twoCornerEdgeMapCode booleanCrossWestGuardCode
    ⟨3, by decide⟩ ⟨430, by decide⟩

/-- The guarded Boolean crossover is plane. -/
theorem booleanCrossGuardedCode_isPlane :
    booleanCrossGuardedCode.IsPlane :=
  booleanCrossGuardedInput.property

/-- The guarded Boolean crossover has `740` darts. -/
theorem booleanCrossGuardedCode_dartCount :
    booleanCrossGuardedCode.dartCount = 740 := by rfl

/-- Neither internal guard insertion changes the exterior 24-cycle.
The inclusions are numeric casts, so the displayed darts keep their
original numbers. -/
def booleanCrossGuardedOuterFaceWalk (index : Fin 24) : Fin 740 :=
  pendantOldDart booleanCrossWestGuardCode
    (pendantOldDart booleanCrossFourCornerCode
      (booleanCrossFourCornerOuterFaceWalk index))

end SymPlGH.Problem
