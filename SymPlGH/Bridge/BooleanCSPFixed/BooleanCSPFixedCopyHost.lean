module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPalette
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalPlanarBridge
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily

/-!
# Literal planar Boolean CSP host with temporary copy labels

The direct public incidence code is formed over an input-specific
extension that lists one high-arity copy label per source variable.
All right-side constraint and marker rows use labels already present
in the fixed palette. A supplied marker schedule certifies its actual
planarity. This is the host for subsequent fixed-spider substitution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

noncomputable abbrev temporaryCopyLabels :
    List (Statement.Signature P.K 2) :=
  booleanDirectCopySignatures problem embedding.numbering

noncomputable abbrev directResource :
    BooleanCSPDirectPaletteResource problem
      (embedding.numbering.copyPortOrder problem)
      (P.palette.extend (temporaryCopyLabels P problem embedding) []) :=
  right.direct problem embedding.numbering P.palette

/-- The exact canonical-map equality required to attach all marker
leaves to the supplied planar occurrence-incidence map. -/
def BooleanCSPTemporaryTargetMapMatches
    (schedule : MapCode.MarkerLeafSchedule) : Prop :=
  embedding.numbering.physicalTargetMap problem
      (embedding.numbering.copyPortOrder problem)
      (P.palette.extend (temporaryCopyLabels P problem embedding) [])
      (directResource P problem embedding right) =
    schedule.build (Fintype.card problem.Variable)
      (toMapCode (embedding.numbering.rawCode problem)
        (canonicalRotation (embedding.numbering.rawCode problem)
          (embedding.numbering.leftIncidence problem)
          (embedding.numbering.rightIncidence problem)))

/-- The temporary direct target is a genuine public plane input over
the input-specific extension; it retains every repeated occurrence
and every isolated-variable marker. -/
noncomputable def temporaryCopyPlaneInput
    (schedule : MapCode.MarkerLeafSchedule)
    (hmatch : BooleanCSPTemporaryTargetMapMatches
      P problem embedding right schedule) :
    PlaneInput (P.extend (temporaryCopyLabels P problem embedding) []) :=
  embedding.physicalPlaneInput
    (P.extend (temporaryCopyLabels P problem embedding) [])
    problem (embedding.numbering.copyPortOrder problem)
    (directResource P problem embedding right) schedule hmatch

/-- Exact value of the literal public temporary host. -/
theorem temporaryCopyPlaneInput_value
    (schedule : MapCode.MarkerLeafSchedule)
    (hmatch : BooleanCSPTemporaryTargetMapMatches
      P problem embedding right schedule) :
    holant (P.palette.extend (temporaryCopyLabels P problem embedding) [])
      (temporaryCopyPlaneInput P problem embedding right
        schedule hmatch).val = problem.partitionFunction :=
  embedding.physicalPlaneInput_value
    (P.extend (temporaryCopyLabels P problem embedding) [])
    problem (embedding.numbering.copyPortOrder problem)
    (directResource P problem embedding right) schedule hmatch

/-- A closed labelled planar code whose vertices still carry the
temporary copy labels. It is ready for certified oriented insertion. -/
noncomputable def temporaryCopyClosedHost
    (schedule : MapCode.MarkerLeafSchedule)
    (hmatch : BooleanCSPTemporaryTargetMapMatches
      P problem embedding right schedule) :
    ClosedPalettePlaneCode
      (P.palette.extend (temporaryCopyLabels P problem embedding) []) where
  code := closedLabelledPlaneInput
    (P.extend (temporaryCopyLabels P problem embedding) [])
      (temporaryCopyPlaneInput P problem embedding right schedule hmatch)
  plane := closedLabelledPlaneInput_palettePlaneCode
    (P.extend (temporaryCopyLabels P problem embedding) [])
      (temporaryCopyPlaneInput P problem embedding right schedule hmatch)
  closed := rfl

/-- The closed host diagram has exactly the source CSP partition
function; its initial free-circle count is zero. -/
theorem temporaryCopyClosedHost_value
    (schedule : MapCode.MarkerLeafSchedule)
    (hmatch : BooleanCSPTemporaryTargetMapMatches
      P problem embedding right schedule) :
    (temporaryCopyClosedHost P problem embedding right
      schedule hmatch).diagramValue = problem.partitionFunction := by
  calc
    _ = holant
        (P.palette.extend (temporaryCopyLabels P problem embedding) [])
        (temporaryCopyPlaneInput P problem embedding right schedule hmatch).val := by
      exact closedLabelledPlaneInput_evaluate
        (P.extend (temporaryCopyLabels P problem embedding) [])
        (temporaryCopyPlaneInput P problem embedding right schedule hmatch)
    _ = problem.partitionFunction :=
      temporaryCopyPlaneInput_value P problem embedding right schedule hmatch

end SymPlGH.Bridge
