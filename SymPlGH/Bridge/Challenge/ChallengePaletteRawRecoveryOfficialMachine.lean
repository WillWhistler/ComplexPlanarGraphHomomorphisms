module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryDependentMachine
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoverySize
public import SymPlGH.Bridge.Challenge.ChallengeOfficialOutputEncoding

/-!
# Official planar-input output of palette-code recovery

The flat recovery machine emits the dependent raw-code bits. The
serializer changes those bits to the statement's official three-bit
alphabet representation. The source carries the palette and plane
certificate needed to package the output as a valid `PlaneInput`.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Statement
open SymPlGH.Bridge.ClosedPortTableUniform

/-- Recovering the plane input from a closed palette code runs in polynomial time in the raw-backed
    encodings. -/
theorem recoverClosedPaletteInput_polytime_rawBacked
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (recoverClosedPaletteInput P) := by
  apply PolytimeComputable.transport_encoding
    (inputMap := fun input : ClosedPaletteCode P => input.val)
    (function := recoverClosedPaletteInput P)
    (raw := recoveredFlatCodeProgram.polytime)
  · intro input
    rfl
  · intro input
    change flatCodeEncoding.encode (recoveredFlatCodeByTables input.val) =
      rawCodeBitEncoding.encode (recoverClosedPaletteInput P input).val
    rw [recoveredFlatCodeByTables_eq_flattenCode input.val
      input.property.1.wellFormed input.property.2
      input.property.1.colorConsistent.2]
    exact flattenCode_encode_eq (recoverClosedPaletteInput P input).val

/-- Recovering the plane input from a closed palette code has polynomial output size. -/
theorem recoverClosedPaletteInput_outputSize_rawBackedMachine
    {d : ℕ} (P : Presentation d) :
    PolynomialOutputSize
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputRawBackedBitEncoding P)
      (recoverClosedPaletteInput P) := by
  apply PolynomialOutputSize.transport_encoding
    (inputMap := fun input : ClosedPaletteCode P => input.val)
    (function := recoverClosedPaletteInput P)
    (raw := recoveredFlatCodeProgram.outputSize)
  · intro input
    rfl
  · intro input
    change flatCodeEncoding.encode (recoveredFlatCodeByTables input.val) =
      rawCodeBitEncoding.encode (recoverClosedPaletteInput P input).val
    rw [recoveredFlatCodeByTables_eq_flattenCode input.val
      input.property.1.wellFormed input.property.2
      input.property.1.colorConsistent.2]
    exact flattenCode_encode_eq (recoverClosedPaletteInput P input).val

/-- Recovering the plane input from a closed palette code runs in polynomial time with official
    output. -/
theorem recoverClosedPaletteInput_polytime_official
    {d : ℕ} (P : Presentation d) :
    PolytimeComputable
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputBitEncoding P)
      (recoverClosedPaletteInput P) := by
  simpa only [Function.comp_def, id_eq] using
    (PolytimeComputable.comp
      (planeInput_rawBackedToOfficial_polytime P)
      (recoverClosedPaletteInput_polytime_rawBacked P)
      (recoverClosedPaletteInput_outputSize_rawBackedMachine P))

/-- The program recovering the official plane input of a closed palette code. -/
noncomputable def recoverClosedPaletteInputOfficialProgram
    {d : ℕ} (P : Presentation d) :
    SymPlGH.Complexity.Structured.Program
      (ClosedPaletteCode P) (PlaneInput P)
      (closedPaletteCodeRawBackedBitEncoding P)
      (planeInputBitEncoding P) where
  run := recoverClosedPaletteInput P
  outputSize := recoverClosedPaletteInput_polynomialOutputSize_rawBacked P
  polytime := recoverClosedPaletteInput_polytime_official P

end SymPlGH.Bridge
