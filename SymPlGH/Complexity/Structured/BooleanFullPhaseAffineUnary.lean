module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseAtProgram
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# Physical unary phase after an affine Boolean shift

The input carries a full-phase packet, an offset word and one
generator word. The program evaluates the packet at the offset and
at the offset XOR generator, then subtracts their phase tags modulo
four. This is one reusable cell of the affine-support packet printer.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

abbrev BooleanFullPhaseAffineUnary.Word := List Bool
open BooleanFullPhaseAffineUnary
abbrev BooleanFullPhaseAffineUnary.W := listBitEncoding boolBitEncoding
abbrev BooleanFullPhaseAffineUnary.Packet := BooleanFullPhaseBranchInput
abbrev BooleanFullPhaseAffineUnary.PacketEncoding := booleanFullPhaseBranchInputEncoding
abbrev BooleanFullPhaseAffineUnary.Input := (Packet × Word) × Word
abbrev BooleanFullPhaseAffineUnary.InputEncoding :=
  prodBitEncoding (prodBitEncoding PacketEncoding W) W

/-- Difference of two physical mod-four phase tags. -/
def booleanPhase4Sub (first second : Fin 4) : Fin 4 :=
  phaseFin4 ((first.val : ZMod 4) - second.val)

/-- Fixed finite-table machine for subtraction modulo four. -/
noncomputable def booleanPhase4SubProgram :
    Program (Fin 4 × Fin 4) (Fin 4)
      (prodBitEncoding phase4BitEncoding phase4BitEncoding)
      phase4BitEncoding :=
  ofFiniteDomain
    (prodBitEncoding phase4BitEncoding phase4BitEncoding)
    phase4BitEncoding
    (fun input => booleanPhase4Sub input.1 input.2)

/-- The program subtracts two `Fin 4` phase tags. -/
@[simp] theorem booleanPhase4SubProgram_run
    (first second : Fin 4) :
    booleanPhase4SubProgram.run (first, second) =
      booleanPhase4Sub first second := rfl

/-- Physical phase difference after toggling one supplied Boolean
generator relative to a supplied offset. -/
def booleanFullPhaseAffineUnary (input : Input) : Fin 4 :=
  booleanPhase4Sub
    (booleanFullPhaseAt input.1.1
      (boolRowXorPadded input.1.2 input.2))
    (booleanFullPhaseAt input.1.1 input.1.2)

/-- Standard-TM2 program for one translated unary phase tag. -/
noncomputable def booleanFullPhaseAffineUnaryProgram :
    Program Input (Fin 4) InputEncoding phase4BitEncoding := by
  let source := projectFirst (prodBitEncoding PacketEncoding W) W
  let generator := projectSecond
    (prodBitEncoding PacketEncoding W) W
  let packet := (projectFirst PacketEncoding W).comp source
  let offset := (projectSecond PacketEncoding W).comp source
  let shiftedWord := boolRowXorPaddedProgram.comp
    (offset.fanout generator)
  let shifted := booleanFullPhaseAtProgram.comp
    (packet.fanout shiftedWord)
  let base := booleanFullPhaseAtProgram.comp
    (packet.fanout offset)
  exact booleanPhase4SubProgram.comp (shifted.fanout base)

/-- The affine unary program computes the unary phase of the packet shifted by the offset in the
    direction of the generator. -/
@[simp] theorem booleanFullPhaseAffineUnaryProgram_run
    (packet : Packet) (offset generator : Word) :
    booleanFullPhaseAffineUnaryProgram.run
      ((packet, offset), generator) =
      booleanFullPhaseAffineUnary ((packet, offset), generator) := by
  simp [booleanFullPhaseAffineUnaryProgram,
    booleanFullPhaseAffineUnary,
    booleanFullPhaseAtProgram_run,
    booleanPhase4SubProgram_run,
    boolRowXorPaddedProgram_run]

end SymPlGH.Complexity.Structured
