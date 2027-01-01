module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTargetCode

/-!
# The physical Boolean CSP target as a plane public query

The target code, palette match, and well-formedness are constructed from
the direct palette resource.  The remaining geometric certificate says
that the target's canonical map is the result of the supplied schedule
of pendant marker additions to the planar occurrence-incidence map.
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
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)

/-- The canonical combinatorial map of the actual numbered target. -/
noncomputable def BooleanCSPIncidenceCodeOrder.physicalTargetMap
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette) : MapCode :=
  let target := numbering.physicalTargetCode problem order palette resource
  let hwell := numbering.physical_target_well_formed
    problem order palette resource
  toMapCode target
    (canonicalRotation target hwell.2.2.1 hwell.2.2.2)

/-- The direct physical target is planar if its canonical map equals
the map reconstructed by the schedule of marker leaves. -/
theorem BooleanCSPPlanarIncidenceInput.physical_target_plane
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (palette : Palette R 2)
    (resource : BooleanCSPDirectPaletteResource
      problem order palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (targetMapMatches :
      embedding.numbering.physicalTargetMap
        problem order palette resource =
      schedule.build (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem)))) :
    (embedding.numbering.physicalTargetCode
      problem order palette resource).IsPlane := by
  have hmatch := embedding.toPlanarMatch problem order palette
    (embedding.numbering.physicalTargetCode problem order palette resource)
    (embedding.numbering.physicalRawMatch problem order palette resource)
    (embedding.numbering.physical_target_well_formed
      problem order palette resource)
    schedule targetMapMatches
  exact (hmatch.targetPlane_and_edgeCount problem order palette
    (embedding.numbering.physicalTargetCode problem order palette resource)
    (embedding.numbering.rawCode problem)).1

/-- This official query is built from the concrete target rows and the
exact fixed-palette resource, with no abstract row-product matching data. -/
noncomputable def BooleanCSPPlanarIncidenceInput.physicalPlaneInput
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order P.palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (targetMapMatches :
      embedding.numbering.physicalTargetMap
        problem order P.palette resource =
      schedule.build (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem)))) :
    PlaneInput P :=
  ⟨embedding.numbering.physicalTargetCode problem order P.palette resource,
    embedding.numbering.physical_target_well_formed
      problem order P.palette resource,
    embedding.physical_target_plane problem order P.palette resource
      schedule targetMapMatches⟩

/-- Its exact public Holant value is the source Boolean CSP value. -/
theorem BooleanCSPPlanarIncidenceInput.physicalPlaneInput_value
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (order : BooleanCopyPortOrder problem)
    (resource : BooleanCSPDirectPaletteResource
      problem order P.palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (targetMapMatches :
      embedding.numbering.physicalTargetMap
        problem order P.palette resource =
      schedule.build (Fintype.card problem.Variable)
        (toMapCode (embedding.numbering.rawCode problem)
          (canonicalRotation (embedding.numbering.rawCode problem)
            (embedding.numbering.leftIncidence problem)
            (embedding.numbering.rightIncidence problem)))) :
    holant P.palette
        (embedding.physicalPlaneInput P problem order resource
          schedule targetMapMatches).val =
      problem.partitionFunction :=
  embedding.numbering.physical_target_value problem order
    P.palette resource

end SymPlGH.Bridge
