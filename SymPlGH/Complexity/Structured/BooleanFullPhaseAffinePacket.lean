module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseAffinePolar
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical full-phase packet under an affine Boolean map

The input is a represented full-phase packet, one offset word and a
physically framed list of generator words. A standard-TM2 program
prints the phase at the offset, one translated unary tag per
generator, and a complete square polar matrix. All variable-size
loops traverse the generator frames or matrix frames already in the
input. Semantic representation is proved in a separate module.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev BooleanFullPhaseAffinePacket.Word := List Bool
open BooleanFullPhaseAffinePacket
abbrev BooleanFullPhaseAffinePacket.Words := List Word
abbrev BooleanFullPhaseAffinePacket.W := listBitEncoding boolBitEncoding
abbrev BooleanFullPhaseAffinePacket.WW := listBitEncoding W
abbrev BooleanFullPhaseAffinePacket.Packet := BooleanFullPhaseBranchInput
abbrev BooleanFullPhaseAffinePacket.PacketEncoding := booleanFullPhaseBranchInputEncoding
abbrev Coset := Word × Words
abbrev BooleanFullPhaseAffinePacket.CosetEncoding := prodBitEncoding W WW
abbrev BooleanFullPhaseAffinePacket.Input := Packet × Coset
abbrev BooleanFullPhaseAffinePacket.InputEncoding := prodBitEncoding PacketEncoding CosetEncoding
abbrev BooleanFullPhaseAffinePacket.Output := Fin 4 × BooleanFullPhaseBranchInput
abbrev BooleanFullPhaseAffinePacket.OutputEncoding :=
  prodBitEncoding phase4BitEncoding booleanFullPhaseBranchInputEncoding

/-- The complete phase packet selected by one physical affine
offset and generator family. -/
def booleanFullPhaseAffinePacket (input : Input) : Output :=
  let packet := input.1
  let offset := input.2.1
  let generators := input.2.2
  (booleanFullPhaseAt packet offset,
    ((generators.map fun first =>
      generators.map fun second =>
        booleanFullPhaseAffinePolar ((packet, first), second)),
     generators.map fun generator =>
       booleanFullPhaseAffineUnary ((packet, offset), generator)))

/-- One polar matrix row, retaining the first generator and packet
while traversing every second-generator frame. -/
noncomputable def booleanFullPhaseAffinePolarRowProgram :
    Program ((Packet × Word) × Words) (List Bool)
      (prodBitEncoding (prodBitEncoding PacketEncoding W) WW) W :=
  retainedWordRow booleanFullPhaseAffinePolarProgram

/-- One output polar row from the packet, all generators and a
selected first generator. -/
noncomputable def booleanFullPhaseAffinePolarMatrixRowProgram :
    Program ((Packet × Words) × Word) (List Bool)
      (prodBitEncoding (prodBitEncoding PacketEncoding WW) W) W := by
  let source := projectFirst (prodBitEncoding PacketEncoding WW) W
  let first := projectSecond (prodBitEncoding PacketEncoding WW) W
  let packet := (projectFirst PacketEncoding WW).comp source
  let generators := (projectSecond PacketEncoding WW).comp source
  exact booleanFullPhaseAffinePolarRowProgram.comp
    ((packet.fanout first).fanout generators)

/-- Complete source-paid square polar matrix on the physical
generator list. -/
noncomputable def booleanFullPhaseAffinePolarMatrixProgram :
    Program (Packet × Words) BooleanMatrix
      (prodBitEncoding PacketEncoding WW) booleanMatrixEncoding := by
  let generators := projectSecond PacketEncoding WW
  exact (retainedWordRow
    booleanFullPhaseAffinePolarMatrixRowProgram).comp
      ((Program.identity (prodBitEncoding PacketEncoding WW)).fanout
        generators)

/-- The program computes the polar matrix of the packet on all pairs of generators. -/
@[simp] theorem booleanFullPhaseAffinePolarMatrixProgram_run
    (packet : Packet) (generators : Words) :
    booleanFullPhaseAffinePolarMatrixProgram.run
      (packet, generators) =
      generators.map (fun first =>
        generators.map (fun second =>
          booleanFullPhaseAffinePolar ((packet, first), second))) := by
  simp [booleanFullPhaseAffinePolarMatrixProgram,
    booleanFullPhaseAffinePolarMatrixRowProgram,
    booleanFullPhaseAffinePolarRowProgram]

/-- One standard-TM2 printer for the constant phase and the full
pulled-back quadratic packet. -/
noncomputable def booleanFullPhaseAffinePacketProgram :
    Program Input Output InputEncoding OutputEncoding := by
  let packet := projectFirst PacketEncoding CosetEncoding
  let coset := projectSecond PacketEncoding CosetEncoding
  let offset := (projectFirst W WW).comp coset
  let generators := (projectSecond W WW).comp coset
  let constant := booleanFullPhaseAtProgram.comp
    (packet.fanout offset)
  let unary := (retainedWordRow
    booleanFullPhaseAffineUnaryProgram).comp
      ((packet.fanout offset).fanout generators)
  let polar := booleanFullPhaseAffinePolarMatrixProgram.comp
    (packet.fanout generators)
  exact constant.fanout (polar.fanout unary)

/-- The affine packet program computes the full-phase packet of the pullback along the affine map
    given by the offset and the generators. -/
@[simp] theorem booleanFullPhaseAffinePacketProgram_run
    (packet : Packet) (offset : Word) (generators : Words) :
    booleanFullPhaseAffinePacketProgram.run
      (packet, (offset, generators)) =
      booleanFullPhaseAffinePacket
        (packet, (offset, generators)) := by
  simp [booleanFullPhaseAffinePacketProgram,
    booleanFullPhaseAffinePacket,
    booleanFullPhaseAffinePolarMatrixProgram_run]

end SymPlGH.Complexity.Structured
