module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidenceBaseCode

/-!
# A planar incidence input for a numbered Boolean CSP

The source code stores an ordered constraint scope but no embedding.
For a planar source, supply a cyclic order at each variable and a
planarity proof for the resulting occurrence-incidence map.  A marker
schedule then reconstructs the public target map by one leaf addition
per variable.  The actual palette and row-value matches of the target
are further data, independent of the planar geometry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source

variable {R : Type} [CommSemiring R]
    (problem : WeightedInstance R 2)

/-- The concrete incidence code with the local cyclic orders of a
supplied planar embedding.  The map-plane field is the geometric input
absent from an ordinary numeric CSP record. -/
structure BooleanCSPPlanarIncidenceInput where
  numbering : BooleanCSPIncidenceCodeOrder problem
  baseMapPlane :
    (toMapCode (numbering.rawCode problem)
      (canonicalRotation (numbering.rawCode problem)
        (numbering.leftIncidence problem)
        (numbering.rightIncidence problem))).IsPlanar

/-- A scheduled sequence of marker leaves reconstructs the public map
from the concrete occurrence-incidence embedding.  The exact target-map
equality checks the chosen locations and dart numbering; the row-product
resource checks the supplied palette's values. -/
noncomputable def BooleanCSPPlanarIncidenceInput.toPlanarMatch
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (target : RawCode)
    (rowMatch : BooleanCSPRawIncidenceMatch
      problem order palette target)
    (targetWellFormed : target.WellFormed palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (targetMapMatches :
      toMapCode target
        (canonicalRotation target
          targetWellFormed.2.2.1 targetWellFormed.2.2.2) =
      schedule.build (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem)))) :
    BooleanCSPPlanarIncidenceMatch problem order palette target
      (embedding.numbering.rawCode problem) := by
  refine {
    toBooleanCSPRawIncidenceMatch := rowMatch
    baseRotation := canonicalRotation (embedding.numbering.rawCode problem)
      (embedding.numbering.leftIncidence problem)
      (embedding.numbering.rightIncidence problem)
    baseRotationMatches := embedding.numbering.canonical_rotation_matches problem
    baseLeftIncidence := embedding.numbering.leftIncidence problem
    baseRightIncidence := embedding.numbering.rightIncidence problem
    baseMapPlane := embedding.baseMapPlane
    targetWellFormed := targetWellFormed
    markerTrace := ?_ }
  rw [targetMapMatches]
  exact schedule.build_steps (Fintype.card problem.Variable)
    (toMapCode (embedding.numbering.rawCode problem)
      (canonicalRotation (embedding.numbering.rawCode problem)
        (embedding.numbering.leftIncidence problem)
        (embedding.numbering.rightIncidence problem)))

/-- The geometric input, marker reconstruction, and fixed-palette row
matches construct an official plane Holant query. -/
noncomputable def BooleanCSPPlanarIncidenceInput.toPlaneInput
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (target : RawCode)
    (rowMatch : BooleanCSPRawIncidenceMatch
      problem order P.palette target)
    (targetWellFormed : target.WellFormed P.palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (targetMapMatches :
      toMapCode target
        (canonicalRotation target
          targetWellFormed.2.2.1 targetWellFormed.2.2.2) =
      schedule.build (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem)))) :
    PlaneInput P :=
  (embedding.toPlanarMatch problem order P.palette target
    rowMatch targetWellFormed schedule targetMapMatches).toPlaneInput
      P problem order (embedding.numbering.rawCode problem) target

/-- The official query has exactly the original Boolean CSP value. -/
theorem BooleanCSPPlanarIncidenceInput.toPlaneInput_value
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (target : RawCode)
    (rowMatch : BooleanCSPRawIncidenceMatch
      problem order P.palette target)
    (targetWellFormed : target.WellFormed P.palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (targetMapMatches :
      toMapCode target
        (canonicalRotation target
          targetWellFormed.2.2.1 targetWellFormed.2.2.2) =
      schedule.build (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem)))) :
    holant P.palette
        (embedding.toPlaneInput P problem order target rowMatch
          targetWellFormed schedule targetMapMatches).val =
      problem.partitionFunction :=
  (embedding.toPlanarMatch problem order P.palette target
    rowMatch targetWellFormed schedule targetMapMatches).toPlaneInput_value
      P problem order (embedding.numbering.rawCode problem) target

end SymPlGH.Bridge
