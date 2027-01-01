module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalSourceFixedCopyQuery

/-!
# Numeric CSP incidence source to fixed-copy target

The input word contains a numeric CSP instance, the cyclic occurrence rows
at its variables, and every right-palette label. Under the erased exact
incidence checks, the base and target printers produce the literal query
used by the fixed-copy compiler. The planar rotation certificate is the
supplied incidence embedding, not an input word printed by this module.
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

abbrev BaseBits := physicalBooleanCSPBaseIncidenceBitEncoding
abbrev BooleanCSPPhysicalSourceNumericPipeline.LabelsBits :=
  prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding
open BooleanCSPPhysicalSourceNumericPipeline
abbrev BooleanCSPPhysicalSourceNumericPipeline.InputBits := prodBitEncoding BaseBits LabelsBits
private noncomputable abbrev Copies :=
  booleanDirectCopySignatures problem embedding.numbering
private noncomputable abbrev Extended := P.extend (Copies P problem embedding) []

/-- The physical base-incidence printer has precisely the semantic base
numeric code whenever the physical source passes the incidence checks. -/
theorem physicalBooleanCSPBaseNumericProgram_exact
    (input : PhysicalBooleanCSPBaseIncidence)
    (hmatch : input.Matches problem embedding.numbering) :
    physicalBooleanCSPBaseNumericProgram.run input =
      (embedding.numbering.rawCode problem).toNumeric := by
  rw [physicalBooleanCSPBaseNumericProgram_run]
  rcases input with ⟨code, rotations⟩
  rcases hmatch with ⟨hedge, hleft, hright⟩
  simp only at hedge hleft hright
  have hleftNumeric :
      rotations.map (fun row => (0, row)) =
        (embedding.numbering.rawCode problem).left.map Row.toNumeric := by
    rw [hleft]
    simp only [BooleanCSPIncidenceCodeOrder.rawCode, List.map_ofFn]
    congr 1
  have hrightNumeric :
      ((code.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range code.scopeEntryCount)).map (fun row => (0, row)) =
        (embedding.numbering.rawCode problem).right.map Row.toNumeric := by
    rw [hright]
    simp only [BooleanCSPIncidenceCodeOrder.rawCode, List.map_ofFn]
    congr 1
  change
    (code.scopeEntryCount,
      (rotations.map (fun row => (0, row)),
        ((code.constraints.map (fun item => item.scope.length)).splitLengths
          (List.range code.scopeEntryCount)).map (fun row => (0, row)))) = _
  rw [hleftNumeric, hrightNumeric, hedge]
  rfl

/-- The complete numeric temporary target is printed from the numeric CSP,
variable rotations, and right-palette label frames. -/
noncomputable def physicalNumericTemporaryTargetProgram :
    Program (PhysicalBooleanCSPBaseIncidence × PhysicalTemporaryRightLabels)
      NumericCode InputBits numericCodeBitEncoding :=
  (numericTemporaryTargetProgram P.palette.left.length).comp
    (physicalBooleanCSPBaseNumericProgram.mapFirst LabelsBits)

/-- The temporary target program computes the numeric temporary target. -/
@[simp] theorem physicalNumericTemporaryTargetProgram_run
    (input : PhysicalBooleanCSPBaseIncidence × PhysicalTemporaryRightLabels) :
    (physicalNumericTemporaryTargetProgram P).run input =
      (numericTemporaryTargetProgram P.palette.left.length).run
        (physicalBooleanCSPBaseNumericProgram.run input.1, input.2) := rfl

end SymPlGH.Bridge
