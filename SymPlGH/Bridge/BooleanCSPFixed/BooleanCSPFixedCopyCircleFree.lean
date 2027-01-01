module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyDecoder
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionUnitScalar
public import SymPlGH.Bridge.Boolean.BooleanFiniteCopySpiderCircles
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionZeroCircles

/-!
# Exact fixed-copy public value

The fixed copy spiders have neither projective scalar corrections nor free
circle factors. Their substitution into the planar Boolean CSP host thus
preserves the partition function exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source

variable {K : Type} [Field K]
    (problem : WeightedInstance K 2)
    (palette : Palette K 2)
    (resource : BooleanFiniteCopyResource palette)

/-- The closed host with temporary copy spiders has no free circles. -/
theorem temporaryCopyClosedHost_circles
    (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette)
    (schedule : MapCode.MarkerLeafSchedule)
    (hmatch : BooleanCSPTemporaryTargetMapMatches
      P problem embedding right schedule) :
    (temporaryCopyClosedHost P problem embedding right
      schedule hmatch).code.shape.circles = 0 := by
  rfl

end SymPlGH.Bridge
