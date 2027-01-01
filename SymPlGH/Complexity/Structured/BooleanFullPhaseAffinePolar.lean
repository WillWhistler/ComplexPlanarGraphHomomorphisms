module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseAffineUnary

/-!
# Physical polar coefficient after a Boolean linear pullback

The input carries a full-phase packet and two framed generator
words. The program evaluates the phase at each generator and their
XOR, then reads the resulting even mod-four difference as a Boolean
polar coefficient. Correctness under a represented quadratic packet
and full-width generators is proved separately.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Algorithm.Pfaffian

abbrev BooleanFullPhaseAffinePolar.Word := List Bool
open BooleanFullPhaseAffinePolar
abbrev BooleanFullPhaseAffinePolar.W := listBitEncoding boolBitEncoding
abbrev BooleanFullPhaseAffinePolar.Packet := BooleanFullPhaseBranchInput
abbrev BooleanFullPhaseAffinePolar.PacketEncoding := booleanFullPhaseBranchInputEncoding
abbrev BooleanFullPhaseAffinePolar.Input := (Packet × Word) × Word
abbrev BooleanFullPhaseAffinePolar.InputEncoding :=
  prodBitEncoding (prodBitEncoding PacketEncoding W) W

/-- Read the polar bit from the three mod-four phase tags. The
formula is total even for packets that do not represent a quadratic
phase. -/
def booleanPhase4PolarBit
    (sum first second : Fin 4) : Bool :=
  decide (((sum.val : ZMod 4) - first.val - second.val) = 2)

/-- One fixed finite-table machine for the three-tag polar test. -/
noncomputable def booleanPhase4PolarBitProgram :
    Program ((Fin 4 × Fin 4) × Fin 4) Bool
      (prodBitEncoding
        (prodBitEncoding phase4BitEncoding phase4BitEncoding)
        phase4BitEncoding)
      boolBitEncoding :=
  ofFiniteDomain
    (prodBitEncoding
      (prodBitEncoding phase4BitEncoding phase4BitEncoding)
      phase4BitEncoding)
    boolBitEncoding
    (fun input => booleanPhase4PolarBit
      input.1.1 input.1.2 input.2)

/-- Polar bit selected by a physical full-phase packet and two
supplied Boolean generator words. -/
def booleanFullPhaseAffinePolar (input : Input) : Bool :=
  booleanPhase4PolarBit
    (booleanFullPhaseAt input.1.1
      (boolRowXorPadded input.1.2 input.2))
    (booleanFullPhaseAt input.1.1 input.1.2)
    (booleanFullPhaseAt input.1.1 input.2)

/-- Standard-TM2 program for one pulled-back polar coefficient. -/
noncomputable def booleanFullPhaseAffinePolarProgram :
    Program Input Bool InputEncoding boolBitEncoding := by
  let source := projectFirst (prodBitEncoding PacketEncoding W) W
  let second := projectSecond
    (prodBitEncoding PacketEncoding W) W
  let packet := (projectFirst PacketEncoding W).comp source
  let first := (projectSecond PacketEncoding W).comp source
  let sumWord := boolRowXorPaddedProgram.comp
    (first.fanout second)
  let sumPhase := booleanFullPhaseAtProgram.comp
    (packet.fanout sumWord)
  let firstPhase := booleanFullPhaseAtProgram.comp
    (packet.fanout first)
  let secondPhase := booleanFullPhaseAtProgram.comp
    (packet.fanout second)
  exact booleanPhase4PolarBitProgram.comp
    ((sumPhase.fanout firstPhase).fanout secondPhase)

/-- The affine polar program computes the polar coefficient of the packet at the two generator
    words. -/
@[simp] theorem booleanFullPhaseAffinePolarProgram_run
    (packet : Packet) (first second : Word) :
    booleanFullPhaseAffinePolarProgram.run
      ((packet, first), second) =
      booleanFullPhaseAffinePolar ((packet, first), second) := by
  simp [booleanFullPhaseAffinePolarProgram,
    booleanFullPhaseAffinePolar,
    booleanPhase4PolarBitProgram,
    booleanFullPhaseAtProgram_run,
    boolRowXorPaddedProgram_run]

end SymPlGH.Complexity.Structured
