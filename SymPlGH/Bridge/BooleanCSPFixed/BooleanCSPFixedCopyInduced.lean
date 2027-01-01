module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPMarkerMapEquality
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyCircleFree

/-!
# Fixed-palette Boolean CSP query in the induced copy-port order

The numbered direct host uses one temporary copy label per variable.
Its marker surgery is determined by the supplied planar incidence
embedding. Substituting the fixed copy spiders gives a public query
over the original palette with the source partition function.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Source

/-- The canonical direct host has the marker schedule's map, with no
separate map-equality premise. -/
theorem BooleanCSPPlanarIncidenceInput.temporaryCopyTargetMapMatches_induced
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette) :
    BooleanCSPTemporaryTargetMapMatches P problem embedding right
      (embedding.numbering.markerSchedule problem) := by
  exact embedding.physicalTargetMap_eq_markerSchedule_induced problem
    (P.palette.extend
      (booleanDirectCopySignatures problem embedding.numbering) [])
    (right.direct problem embedding.numbering P.palette)

end SymPlGH.Bridge
