module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTemporaryNumericCorrect
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyInduced
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPlanarSigningProgram
public import SymPlGH.Bridge.Challenge.ChallengeOfficialOutputEncoding

/-!
# Source-paid temporary fixed-copy target

The physical input carries the base incidence `RawCode` and every right
palette label. The planar occurrence rotation and its planarity proof are
supplied as the semantic certificate. The target query is printed from the
source word; its proof fields contribute no bits. This is a fixed-problem
construction and does not encode a varying CSP or its field presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (embedding : BooleanCSPPlanarIncidenceInput problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

private noncomputable abbrev Copies :=
  booleanDirectCopySignatures problem embedding.numbering
private noncomputable abbrev Extended := P.extend (Copies P problem embedding) []
abbrev BooleanCSPPhysicalTemporaryTargetProgram.LabelsBits :=
  prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding
open BooleanCSPPhysicalTemporaryTargetProgram

/-- The numeric writer accepts exactly the two physical words. -/
noncomputable def rawPhysicalTemporaryNumericProgram :
    Program (RawCode × PhysicalTemporaryRightLabels) NumericCode
      (prodBitEncoding rawCodeBitEncoding LabelsBits)
      numericCodeBitEncoding :=
  (numericTemporaryTargetProgram P.palette.left.length).comp
    (Gaussian.rawCodeToNumericProgram.mapFirst LabelsBits)

/-- The temporary numeric program computes the numeric temporary target. -/
@[simp] theorem rawPhysicalTemporaryNumericProgram_run
    (pair : RawCode × PhysicalTemporaryRightLabels) :
    (rawPhysicalTemporaryNumericProgram P).run pair =
      (numericTemporaryTargetProgram P.palette.left.length).run
        (pair.1.toNumeric, pair.2) := rfl

end SymPlGH.Bridge
