module

public import SymPlGH.Bridge.Finite.FiniteGroupFaceGaugePacketFiberSum
public import Mathlib.Tactic
public import SymPlGH.Source.Numeric.NumericSignedChargeGatePacketUnaryProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Source-paid assembly of a face-gauge CSP instance

The input carries already printed face rows and a root pin row, plus
the dimension-witnessed signed-charge packet. The program appends the
rows and keeps the packet's unary variable count. Thus this assembly
step does not charge a binary number for a unary output dimension.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Bridge

abbrev NumericFaceGaugeWholeAssemblyProgram.Rows := listBitEncoding RawConstraint.bitEncoding
open NumericFaceGaugeWholeAssemblyProgram
abbrev NumericFaceGaugeWholeAssemblyProgram.Fields := prodBitEncoding unaryNatBitEncoding Rows
abbrev Input_numericFaceGaugeWholeAssemblyProgram :=
  prodBitEncoding
    (prodBitEncoding Rows RawConstraint.bitEncoding)
    RawInstance.complexityBitEncoding
abbrev N_numericFaceGaugeWholeAssemblyProgram := natBitEncoding
abbrev B_numericFaceGaugeWholeAssemblyProgram := boolBitEncoding
abbrev NumericFaceGaugeWholeAssemblyProgram.U := unitBitEncoding
abbrev LN_numericFaceGaugeWholeAssemblyProgram := listBitEncoding N_numericFaceGaugeWholeAssemblyProgram
abbrev NumericFaceGaugeWholeAssemblyProgram.Template := prodBitEncoding N_numericFaceGaugeWholeAssemblyProgram LN_numericFaceGaugeWholeAssemblyProgram
abbrev NumericFaceGaugeWholeAssemblyProgram.Templates := listBitEncoding Template
abbrev NumericFaceGaugeWholeAssemblyProgram.Letter := prodBitEncoding N_numericFaceGaugeWholeAssemblyProgram B_numericFaceGaugeWholeAssemblyProgram
abbrev NumericFaceGaugeWholeAssemblyProgram.Word := listBitEncoding Letter
abbrev Request_numericFaceGaugeWholeAssemblyProgram := prodBitEncoding (prodBitEncoding N_numericFaceGaugeWholeAssemblyProgram N_numericFaceGaugeWholeAssemblyProgram) Word
abbrev NumericFaceGaugeWholeAssemblyProgram.Requests := listBitEncoding Request_numericFaceGaugeWholeAssemblyProgram
abbrev NumericFaceGaugeWholeAssemblyProgram.PacketInput :=
  prodBitEncoding (listBitEncoding U)
    (prodBitEncoding (prodBitEncoding Templates N_numericFaceGaugeWholeAssemblyProgram) Requests)
abbrev WholeInput :=
  prodBitEncoding
    (prodBitEncoding Rows RawConstraint.bitEncoding)
    PacketInput

/-- Read the two public fields of a dimension-witnessed raw CSP code
without changing its encoded bytes. -/
noncomputable def rawInstanceUnaryFieldsProgram :
    Program RawInstance RawInstance.Serialised
      RawInstance.complexityBitEncoding Fields := by
  let source := Program.identity RawInstance.complexityBitEncoding
  exact {
    run := RawInstance.serialise
    outputSize := PolynomialOutputSize.transport_encoding
      (rawInputEncoding := RawInstance.complexityBitEncoding)
      (rawOutputEncoding := RawInstance.complexityBitEncoding)
      (inputEncoding := RawInstance.complexityBitEncoding)
      (outputEncoding := Fields)
      (rawFunction := source.run)
      id RawInstance.serialise
      (fun _ => rfl) (fun _ => rfl) source.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawInputEncoding := RawInstance.complexityBitEncoding)
      (rawOutputEncoding := RawInstance.complexityBitEncoding)
      (inputEncoding := RawInstance.complexityBitEncoding)
      (outputEncoding := Fields)
      (rawFunction := source.run)
      id RawInstance.serialise
      (fun _ => rfl) (fun _ => rfl) source.polytime }

/-- Append supplied face and pin rows before a checked packet. The
packet's source-paid unary count is preserved exactly. -/
noncomputable def numericFaceGaugeWholeAssemblyProgram :
    Program ((List RawConstraint × RawConstraint) × RawInstance)
      RawInstance Input_numericFaceGaugeWholeAssemblyProgram RawInstance.complexityBitEncoding := by
  let base : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram
      (prodBitEncoding Rows RawConstraint.bitEncoding) :=
    projectFirst (prodBitEncoding Rows RawConstraint.bitEncoding)
      RawInstance.complexityBitEncoding
  let faceRows : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Rows :=
    (projectFirst Rows RawConstraint.bitEncoding).comp base
  let pin : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram RawConstraint.bitEncoding :=
    (projectSecond Rows RawConstraint.bitEncoding).comp base
  let packet : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram
      RawInstance.complexityBitEncoding :=
    projectSecond (prodBitEncoding Rows RawConstraint.bitEncoding)
      RawInstance.complexityBitEncoding
  let packetFields : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Fields :=
    rawInstanceUnaryFieldsProgram.comp packet
  let count : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows).comp packetFields
  let packetRows : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp packetFields
  let pinRows : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Rows :=
    (singletonFramedList RawConstraint.bitEncoding).comp pin
  let baseRows : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Rows :=
    (appendFramedList RawConstraint.bitEncoding).comp
      (faceRows.fanout pinRows)
  let allRows : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Rows :=
    (appendFramedList RawConstraint.bitEncoding).comp
      (baseRows.fanout packetRows)
  let fields : Program _ _ Input_numericFaceGaugeWholeAssemblyProgram Fields :=
    count.fanout allRows
  have hencode (input :
      (List RawConstraint × RawConstraint) × RawInstance) :
      RawInstance.complexityBitEncoding.encode
          (RawInstance.deserialise (fields.run input)) =
        Fields.encode (fields.run input) := by
    rfl
  exact {
    run := fun input => RawInstance.deserialise (fields.run input)
    outputSize := PolynomialOutputSize.transport_encoding
      id (fun input => RawInstance.deserialise (fields.run input))
      (fun _ => rfl) hencode fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      id (fun input => RawInstance.deserialise (fields.run input))
      (fun _ => rfl) hencode fields.polytime }

/-- The whole assembly keeps the packet's variable count and lists the face rows, then the pin,
    then the packet's constraints. -/
@[simp] theorem numericFaceGaugeWholeAssemblyProgram_run
    (faceRows : List RawConstraint)
    (pin : RawConstraint)
    (packet : RawInstance) :
    numericFaceGaugeWholeAssemblyProgram.run
        ((faceRows, pin), packet) =
      { variableCount := packet.variableCount
        constraints := (faceRows ++ [pin]) ++ packet.constraints } := by
  rfl

/-- Compile the charge packet from source-paid base markers and append
supplied face and pin rows in the same standard-TM2 program. -/
noncomputable def numericFaceGaugeWholeUnaryProgram :
    Program
      ((List RawConstraint × RawConstraint) ×
        (List Unit × ((List SignedGateTemplate × ℕ) ×
          List ((ℕ × ℕ) × List (ℕ × Bool)))))
      RawInstance WholeInput
      RawInstance.complexityBitEncoding := by
  let baseRows : Program _ _ WholeInput
      (prodBitEncoding Rows RawConstraint.bitEncoding) :=
    projectFirst (prodBitEncoding Rows RawConstraint.bitEncoding)
      PacketInput
  let packetInput : Program _ _ WholeInput PacketInput :=
    projectSecond (prodBitEncoding Rows RawConstraint.bitEncoding)
      PacketInput
  let packet : Program _ _ WholeInput
      RawInstance.complexityBitEncoding :=
    numericSignedChargeGatePacketUnaryProgram.comp packetInput
  exact numericFaceGaugeWholeAssemblyProgram.comp
    (baseRows.fanout packet)

/-- The whole assembly has the charge packet variable count and the face rows, the pin and the
    signed charge gate packets as constraints. -/
@[simp] theorem numericFaceGaugeWholeUnaryProgram_run
    (faceRows : List RawConstraint)
    (pin : RawConstraint)
    (markers : List Unit)
    (templates : List SignedGateTemplate)
    (equalityLabel : ℕ)
    (requests : List ((ℕ × ℕ) × List (ℕ × Bool))) :
    numericFaceGaugeWholeUnaryProgram.run
      ((faceRows, pin),
        (markers, ((templates, equalityLabel), requests))) =
      { variableCount :=
          signedChargePacketVariableCount markers.length requests
        constraints := (faceRows ++ [pin]) ++
          numericSignedChargeGatePacketProgram.run
            (((templates, equalityLabel), markers.length),
              requests) } := by
  change numericFaceGaugeWholeAssemblyProgram.run
    ((faceRows, pin),
      numericSignedChargeGatePacketUnaryProgram.run
        (markers, ((templates, equalityLabel), requests))) = _
  rw [numericFaceGaugeWholeAssemblyProgram_run,
    numericSignedChargeGatePacketUnaryProgram_run,
    numericSignedChargeGatePacketInstanceProgram_run]
  rfl

end SymPlGH.Source
