module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionOrder
public import SymPlGH.Bridge.Numeric.NumericRawRightMajorNormalizationProgram
public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine

/-!
# Paid right-major edge names for physical planar substitution outputs

The physical recovery code numbers edges from left ports. The mixed
CSP writer numbers each scope entry from right ports. This module
prints the checked right-major permutation with the numeric
TM2 and returns a typed RawCode in that convention.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Byte-for-byte erasure of dependent edge bounds, charged as a
standard-TM2 identity translation. -/
noncomputable def physicalRawCodeToNumericProgram :
    Program RawCode NumericCode
      rawCodeBitEncoding numericCodeBitEncoding := by
  let numeric := Program.identity numericCodeBitEncoding
  exact {
    run := RawCode.toNumeric
    outputSize := PolynomialOutputSize.transport_encoding
      RawCode.toNumeric RawCode.toNumeric
      rawCode_toNumeric_encode (fun _ => rfl) numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      RawCode.toNumeric RawCode.toNumeric
      rawCode_toNumeric_encode (fun _ => rfl) numeric.polytime }

/-- The numeric program converts a raw code to its numeric form. -/
@[simp] theorem physicalRawCodeToNumericProgram_run (code : RawCode) :
    physicalRawCodeToNumericProgram.run code = code.toNumeric := rfl

/-- A paid complete planar input writer that renames its physical
edge IDs by their positions in the ordered right-port word. -/
noncomputable def planeInputRightMajorRawProgram
    {d : ℕ} (P : Presentation d) :
    Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding := by
  let numeric := numericRawRightMajorCodeProgram.comp
    (physicalRawCodeToNumericProgram.comp
      (erasePlaneInputProgram P))
  let target (input : PlaneInput P) : RawCode :=
    input.val.renameEdges
      (rawCodeRightMajorPermutation input.val
        input.property.1.2.2.2)
  have houtput (input : PlaneInput P) :
      numericCodeBitEncoding.encode (numeric.run input) =
        rawCodeBitEncoding.encode (target input) := by
    have hrun := numericRawRightMajorCodeProgram_typed
      input.val input.property.1.2.2.2
    change numericCodeBitEncoding.encode
        (numericRawRightMajorCodeProgram.run input.val.toNumeric) = _
    rw [hrun]
    exact rawCode_toNumeric_encode (target input)
  exact {
    run := target
    outputSize := PolynomialOutputSize.transport_encoding
      id target (fun _ => rfl) houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      id target (fun _ => rfl) houtput numeric.polytime }

/-- The right-major program renames the edges in right-major order. -/
@[simp] theorem planeInputRightMajorRawProgram_run
    {d : ℕ} (P : Presentation d) (input : PlaneInput P) :
    (planeInputRightMajorRawProgram P).run input =
      input.val.renameEdges
        (rawCodeRightMajorPermutation input.val
          input.property.1.2.2.2) := rfl

end SymPlGH.Bridge
