module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockNumericIndexedProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion

/-! Source-paid cross-before-cycle XZZ replacement fold. The host
edge list is split at a unary input count. Each occurrence receives a
private vertex interval computed from the physical list position. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuXZZBlockNumericFoldProgram := SymPlGH.unaryNatBitEncoding
abbrev N_booleanCSPCaiFuXZZBlockNumericFoldProgram := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZBlockNumericFoldProgram.NN := SymPlGH.prodBitEncoding N_booleanCSPCaiFuXZZBlockNumericFoldProgram N_booleanCSPCaiFuXZZBlockNumericFoldProgram
open BooleanCSPCaiFuXZZBlockNumericFoldProgram
abbrev Row_booleanCSPCaiFuXZZBlockNumericFoldProgram := SymPlGH.listBitEncoding NN
abbrev Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram := SymPlGH.prodBitEncoding U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram
abbrev BooleanCSPCaiFuXZZBlockNumericFoldProgram.RawInput := SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
  (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
    (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram))

noncomputable def xzzTwoBlockNumericPayloadProgram :
    Program
      ((ℕ × List (ℕ × ℕ)) ×
        ((ℕ × List (ℕ × ℕ)) ×
          ((ℕ × List (ℕ × ℕ)) × ℕ)))
      (ℕ × List (ℕ × ℕ)) RawInput Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram := by
  let host := projectFirst Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
    (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
      (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram))
  let firstTail := projectSecond Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
    (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
      (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram))
  let cross := (projectFirst Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
    (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram)).comp firstTail
  let secondTail := (projectSecond Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram
    (SymPlGH.prodBitEncoding Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram)).comp firstTail
  let cycle := (projectFirst Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp secondTail
  let count := (projectSecond Payload_booleanCSPCaiFuXZZBlockNumericFoldProgram U_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp secondTail
  let hostVertices := (projectFirst U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp host
  let hostEdges := (projectSecond U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp host
  let crossVertices := (projectFirst U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp cross
  let crossEdges := (projectSecond U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp cross
  let cycleVertices := (projectFirst U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp cycle
  let cycleEdges := (projectSecond U_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp cycle
  let split := (splitAtFramedList NN).comp
    ((unaryToBinary.comp count).fanout hostEdges)
  let crossRows := (projectFirst Row_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp split
  let cycleRows := (projectSecond Row_booleanCSPCaiFuXZZBlockNumericFoldProgram Row_booleanCSPCaiFuXZZBlockNumericFoldProgram).comp split
  let crossPrivate := predecessorUnary.comp
    (predecessorUnary.comp crossVertices)
  let cyclePrivate := predecessorUnary.comp
    (predecessorUnary.comp cycleVertices)
  let crossLength := (framedListLengthUnary NN).comp crossRows
  let cycleLength := (framedListLengthUnary NN).comp cycleRows
  let crossSpace := mulUnary.comp (crossLength.fanout crossPrivate)
  let cycleSpace := mulUnary.comp (cycleLength.fanout cyclePrivate)
  let vertices := addUnary.comp
    ((addUnary.comp (hostVertices.fanout crossSpace)).fanout cycleSpace)
  let crossRetained := hostVertices.fanout
    (crossEdges.fanout ((constant RawInput N_booleanCSPCaiFuXZZBlockNumericFoldProgram 0).fanout
      (unaryToBinary.comp crossPrivate)))
  let cycleRetained := hostVertices.fanout
    (cycleEdges.fanout ((unaryToBinary.comp crossSpace).fanout
      (unaryToBinary.comp cyclePrivate)))
  let crossOutput := xzzNumericIndexedBlockRowsProgram.comp
    (crossRetained.fanout crossRows)
  let cycleOutput := xzzNumericIndexedBlockRowsProgram.comp
    (cycleRetained.fanout cycleRows)
  let edges := (appendFramedList NN).comp (crossOutput.fanout cycleOutput)
  exact vertices.fanout edges

theorem xzzTwoBlockNumericPayloadProgram_run
    (hostVertices : ℕ) (hostEdges : List (ℕ × ℕ))
    (crossVertices : ℕ) (crossEdges : List (ℕ × ℕ))
    (cycleVertices : ℕ) (cycleEdges : List (ℕ × ℕ))
    (crossCount : ℕ) :
    xzzTwoBlockNumericPayloadProgram.run
      ((hostVertices, hostEdges),
        ((crossVertices, crossEdges),
          ((cycleVertices, cycleEdges), crossCount))) =
      let host : GraphCode := ⟨hostVertices, hostEdges⟩
      let cross : GraphCode := ⟨crossVertices, crossEdges⟩
      let cycle : GraphCode := ⟨cycleVertices, cycleEdges⟩
      let output := xzzTwoBlockNumericCode host cross cycle crossCount
      (output.vertices, output.edges) := by
  simp [xzzTwoBlockNumericPayloadProgram,
    xzzTwoBlockNumericCode, xzzNumericIndexedBlockRowsProgram_run,
    Nat.sub_sub]

/-- A standard-TM2 printer for the exact cross-before-cycle numeric
replacement graph. Vertex counts are unary in both input and output;
every edge row is an ordered framed pair of binary addresses. -/
noncomputable def xzzTwoBlockNumericCodeProgram :
    Program
      (GraphCode × (GraphCode × (GraphCode × ℕ))) GraphCode
      (SymPlGH.prodBitEncoding xzzCapNumericGraphEncoding
        (SymPlGH.prodBitEncoding xzzCapNumericGraphEncoding
          (SymPlGH.prodBitEncoding xzzCapNumericGraphEncoding U_booleanCSPCaiFuXZZBlockNumericFoldProgram)))
      xzzCapNumericGraphEncoding where
  run packet := xzzTwoBlockNumericCode packet.1 packet.2.1
    packet.2.2.1 packet.2.2.2
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun packet : GraphCode × (GraphCode × (GraphCode × ℕ)) =>
        ((packet.1.vertices, packet.1.edges),
          ((packet.2.1.vertices, packet.2.1.edges),
            ((packet.2.2.1.vertices, packet.2.2.1.edges), packet.2.2.2))))
      (function := fun packet : GraphCode × (GraphCode × (GraphCode × ℕ)) =>
        xzzTwoBlockNumericCode packet.1 packet.2.1
          packet.2.2.1 packet.2.2.2)
      (raw := xzzTwoBlockNumericPayloadProgram.outputSize)
    · intro packet; rfl
    · rintro ⟨host, cross, cycle, count⟩
      rw [xzzTwoBlockNumericPayloadProgram_run]
      rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun packet : GraphCode × (GraphCode × (GraphCode × ℕ)) =>
        ((packet.1.vertices, packet.1.edges),
          ((packet.2.1.vertices, packet.2.1.edges),
            ((packet.2.2.1.vertices, packet.2.2.1.edges), packet.2.2.2))))
      (function := fun packet : GraphCode × (GraphCode × (GraphCode × ℕ)) =>
        xzzTwoBlockNumericCode packet.1 packet.2.1
          packet.2.2.1 packet.2.2.2)
      (raw := xzzTwoBlockNumericPayloadProgram.polytime)
    · intro packet; rfl
    · rintro ⟨host, cross, cycle, count⟩
      rw [xzzTwoBlockNumericPayloadProgram_run]
      rfl

/-- The two-block program computes the two-block numeric code. -/
@[simp] theorem xzzTwoBlockNumericCodeProgram_run
    (host cross cycle : GraphCode) (crossCount : ℕ) :
    xzzTwoBlockNumericCodeProgram.run
      (host, (cross, (cycle, crossCount))) =
      xzzTwoBlockNumericCode host cross cycle crossCount := rfl

end SymPlGH.Bridge
