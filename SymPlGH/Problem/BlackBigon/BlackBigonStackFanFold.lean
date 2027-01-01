module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanAppend
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Apply a complete list of black fan visits to one word tape

Every step reads the same measured cut and the current registry.
Even an inherited alias therefore remains at its original address,
while each fan writes its decoder paths and mates to the same tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_blackBigonStackFanFold := natBitEncoding
abbrev BlackBigonStackFanFold.Names := listBitEncoding N_blackBigonStackFanFold
open BlackBigonStackFanFold
abbrev BlackBigonStackFanFold.Orders := listBitEncoding boolBitEncoding
abbrev WordTape := prodBitEncoding addressedWordBits Names
abbrev BlackBigonStackFanFold.Paths := prodBitEncoding decoderStripPathsBits Names
abbrev BlackBigonStackFanFold.Contour := prodBitEncoding rootRosterBits N_blackBigonStackFanFold
abbrev BlackBigonStackFanFold.Clock := prodBitEncoding fieldedCheckerboardStepBits Contour
abbrev BlackBigonStackFanFold.Mark := liveHostProjectorMarkBits
abbrev BlackBigonStackFanFold.Visit := prodBitEncoding N_blackBigonStackFanFold N_blackBigonStackFanFold
abbrev BlackBigonStackFanFold.Receipt := blackBigonStripReceiptBits
abbrev BlackBigonStackFanFold.Fan := blackBigonSeamFanReplayOutputBits

/-- A fan command: a mark, an address pair and the visits. -/
abbrev BlackBigonStackFanCommand := (LiveHostProjectorMark × (ℕ × ℕ)) × List Bool
/-- The bit encoding of `BlackBigonStackFanCommand`. -/
abbrev blackBigonStackFanCommandBits : BitEncoding BlackBigonStackFanCommand :=
  prodBitEncoding (prodBitEncoding Mark Visit) Orders

/-- The carry of the fan fold. -/
abbrev BlackBigonStackFanCarry := (AddressedWord × List ℕ) × (DecoderStripPaths × List ℕ)
/-- The bit encoding of `BlackBigonStackFanCarry`, as pairs of `WordTape` and `Paths`. -/
abbrev blackBigonStackFanCarryBits : BitEncoding BlackBigonStackFanCarry := prodBitEncoding WordTape Paths

/-- The thread of the fan fold. -/
abbrev BlackBigonStackFanThread := (FieldedCheckerboardStep × (RootRoster × ℕ)) × Option BlackBigonStackFanCarry
/-- The bit encoding of `BlackBigonStackFanThread`. -/
abbrev blackBigonStackFanThreadBits : BitEncoding BlackBigonStackFanThread :=
  prodBitEncoding Clock (optionBitEncoding blackBigonStackFanCarryBits)

abbrev BlackBigonStackFanFold.Carry := blackBigonStackFanCarryBits
abbrev State_blackBigonStackFanFold := blackBigonStackFanThreadBits
abbrev BlackBigonStackFanFold.Command := blackBigonStackFanCommandBits
abbrev Input_blackBigonStackFanFold := prodBitEncoding State_blackBigonStackFanFold Command
abbrev BlackBigonStackFanFold.Maybe := optionBitEncoding Carry

/-- The clock of a copy fan. -/
abbrev CopyFanClock := FieldedCheckerboardStep × (RootRoster × ℕ)
/-- The bit encoding of `CopyFanClock`. -/
abbrev copyFanClockBits : BitEncoding CopyFanClock := Clock

/-- Programs selecting a physical copy fan. -/
abbrev PhysicalCopyFanSelector := Program (CopyFanClock × LiveHostProjectorMark)
  (List DecoratedRootSlot) (prodBitEncoding Clock Mark) (listBitEncoding physicalRootPortBits)

/-- The bit encoding of `BlackBigonSeamFanReplayInput`. -/
abbrev copyFanReplayInputBits : BitEncoding BlackBigonSeamFanReplayInput :=
  prodBitEncoding Clock (prodBitEncoding Receipt (prodBitEncoding WordTape
      (prodBitEncoding decoderStripPathsBits Orders)))

/-- Programs replaying a copy fan. -/
abbrev CopyFanReplayProgram := Program BlackBigonSeamFanReplayInput (Option BlackBigonSeamFanReplayOutput)
  copyFanReplayInputBits (optionBitEncoding Fan)

/-- Pass the selected physical arms to the common word and path writer. -/
def physicalCopyFanClockReplayProgram (select : PhysicalCopyFanSelector) : CopyFanReplayProgram := by
  let clock := projectFirst Clock (prodBitEncoding Receipt
      (prodBitEncoding WordTape (prodBitEncoding decoderStripPathsBits Orders)))
  let data := projectSecond Clock (prodBitEncoding Receipt
      (prodBitEncoding WordTape (prodBitEncoding decoderStripPathsBits Orders)))
  let receipt := (projectFirst Receipt (prodBitEncoding WordTape
      (prodBitEncoding decoderStripPathsBits Orders))).comp data
  let registers := prodBitEncoding Names (prodBitEncoding N_blackBigonStackFanFold (prodBitEncoding N_blackBigonStackFanFold N_blackBigonStackFanFold))
  let mark := (projectFirst Mark registers).comp receipt
  let fan := select.comp (clock.fanout mark)
  exact physicalCopyFanReplayProgram.comp ((fan.fanout receipt).fanout
    ((projectSecond Receipt (prodBitEncoding WordTape (prodBitEncoding decoderStripPathsBits Orders))).comp data))

/-- The clock replay program applies the selected fan visits. -/
theorem physicalCopyFanClockReplayProgram_run (select : PhysicalCopyFanSelector) (clock : CopyFanClock)
    (receipt : BlackBigonStripReceipt) (words : AddressedWord) (old : List ℕ) (paths : DecoderStripPaths)
    (oldFirst : List Bool) :
    (physicalCopyFanClockReplayProgram select).run (clock,receipt,(words,old),paths,oldFirst) =
      physicalCopyFanReplayProgram.run ((select.run (clock,receipt.1),receipt),(words,old),paths,oldFirst) := rfl

/-- This selector keeps the original numbered black-bigon contour. -/
def blackBigonCopyFanSelector : PhysicalCopyFanSelector := by
  let clock := projectFirst Clock Mark
  let mark := projectSecond Clock Mark
  let step := (projectFirst fieldedCheckerboardStepBits Contour).comp clock
  let contour := (projectSecond fieldedCheckerboardStepBits Contour).comp clock
  let roots := (projectFirst rootRosterBits N_blackBigonStackFanFold).comp contour
  let next := (projectSecond rootRosterBits N_blackBigonStackFanFold).comp contour
  exact blackBigonOneStripFanProgram.comp ((mark.fanout roots).fanout (step.fanout next))

/-- The fan selector chooses the copy fan from the clock and mark. -/
theorem blackBigonCopyFanSelector_run (clock : CopyFanClock) (mark : LiveHostProjectorMark) :
    blackBigonCopyFanSelector.run (clock,mark) =
      blackBigonOneStripFanProgram.run ((mark,clock.2.1),clock.1,clock.2.2) := rfl

/-- The seam fan replay program is the physical clock replay with the black-bigon selector. -/
theorem blackBigonSeamFanReplayProgram_eq_physical :
    blackBigonSeamFanReplayProgram.run = (physicalCopyFanClockReplayProgram blackBigonCopyFanSelector).run := rfl

/-- Replace the receipt's registry by the current register. Its two
alias addresses and the whole source retain their original numbers. -/
def copyFanStepReadProgram (replay : CopyFanReplayProgram) :
    Program (BlackBigonStackFanThread × BlackBigonStackFanCommand)
    (Option BlackBigonSeamFanReplayOutput) Input_blackBigonStackFanFold (optionBitEncoding Fan) := by
  let current := projectFirst State_blackBigonStackFanFold Command
  let clock := (projectFirst Clock Maybe).comp current
  let pending := (projectSecond Clock Maybe).comp current
  let carry := (optionGetD Carry (([],[]),(([],[]),[]))).comp pending
  let words := (projectFirst WordTape Paths).comp carry
  let paths := (projectSecond WordTape Paths).comp carry
  let directory := (projectSecond decoderStripPathsBits Names).comp paths
  let command := projectSecond State_blackBigonStackFanFold Command
  let anchor := (projectFirst (prodBitEncoding Mark Visit) Orders).comp command
  let mark := (projectFirst Mark Visit).comp anchor
  let cut := (projectSecond Mark Visit).comp anchor
  let source := (projectFirst N_blackBigonStackFanFold N_blackBigonStackFanFold).comp cut
  let firstAlias := (projectSecond N_blackBigonStackFanFold N_blackBigonStackFanFold).comp cut
  let last := successor.comp firstAlias
  let receipt := mark.fanout (directory.fanout (source.fanout (firstAlias.fanout last)))
  let oldPath := (projectFirst decoderStripPathsBits Names).comp paths
  let orders := (projectSecond (prodBitEncoding Mark Visit) Orders).comp command
  let after := replay.comp (clock.fanout (receipt.fanout (words.fanout (oldPath.fanout orders))))
  let reply := optionBitEncoding Fan
  exact (selectByBool reply).comp (((optionIsSome Carry).comp pending).fanout
    (after.fanout (constant Input_blackBigonStackFanFold reply none)))

set_option maxRecDepth 2250 in
/-- One fan step reads the current carry and applies the command. -/
theorem copyFanStepReadProgram_run (replay : CopyFanReplayProgram) (clock : FieldedCheckerboardStep × (RootRoster × ℕ))
    (current : Option BlackBigonStackFanCarry) (command : BlackBigonStackFanCommand) :
    (copyFanStepReadProgram replay).run ((clock,current),command) =
      current.bind (fun placed =>
        let receipt : BlackBigonStripReceipt := (command.1.1,placed.2.2,command.1.2.1,command.1.2.2,command.1.2.2+1)
        replay.run (clock,receipt,placed.1,placed.2.1,command.2)) := by
  simp only [copyFanStepReadProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    successor_run,optionGetD_run,optionIsSome_run,selectByBool_run,constant_run]
  cases current <;> rfl

/-- The chronological black-bigon uses its measured fan before the root change. -/
def blackBigonStackFanStepReadProgram := copyFanStepReadProgram blackBigonSeamFanReplayProgram

set_option maxRecDepth 2250 in
/-- The stack fan step read program applies the seam fan replay to the current carry, with the
    receipt built from the command and the carry. -/
theorem blackBigonStackFanStepReadProgram_run (clock : FieldedCheckerboardStep × (RootRoster × ℕ))
    (current : Option BlackBigonStackFanCarry) (command : BlackBigonStackFanCommand) :
    blackBigonStackFanStepReadProgram.run ((clock,current),command) =
      current.bind (fun placed =>
        let receipt : BlackBigonStripReceipt := (command.1.1,placed.2.2,command.1.2.1,command.1.2.2,command.1.2.2+1)
        blackBigonSeamFanReplayProgram.run (clock,receipt,placed.1,placed.2.1,command.2)) :=
  copyFanStepReadProgram_run blackBigonSeamFanReplayProgram clock current command

attribute [local irreducible] blackBigonStackFanStepReadProgram

/-- Advance the word and registered decoder rows at this visit. -/
def blackBigonStackFanStepProgram : Program (BlackBigonStackFanThread × BlackBigonStackFanCommand)
    BlackBigonStackFanThread Input_blackBigonStackFanFold State_blackBigonStackFanFold := by
  let clock := (projectFirst Clock Maybe).comp (projectFirst State_blackBigonStackFanFold Command)
  let after := blackBigonStackFanStepReadProgram
  let out := (optionGetD Fan (([],[]),(([],[]),[]),[])).comp after
  let placed := (projectFirst WordTape (prodBitEncoding Paths (listBitEncoding Visit))).comp out
  let transported := (projectFirst Paths (listBitEncoding Visit)).comp
    ((projectSecond WordTape (prodBitEncoding Paths (listBitEncoding Visit))).comp out)
  let written := (selectByBool Maybe).comp (((optionIsSome Fan).comp after).fanout
    (((optionSome Carry).comp (placed.fanout transported)).fanout (constant Input_blackBigonStackFanFold Maybe none)))
  exact clock.fanout written

set_option maxRecDepth 2250 in
/-- One stack fan step applies a fan visit to the current carry. -/
theorem blackBigonStackFanStepProgram_run (clock : FieldedCheckerboardStep × (RootRoster × ℕ))
    (current : Option BlackBigonStackFanCarry) (command : BlackBigonStackFanCommand) :
    blackBigonStackFanStepProgram.run ((clock,current),command) =
      (clock,current.bind (fun placed =>
        let receipt : BlackBigonStripReceipt := (command.1.1,placed.2.2,command.1.2.1,command.1.2.2,command.1.2.2+1)
        (blackBigonSeamFanReplayProgram.run (clock, receipt, placed.1, placed.2.1, command.2)).map
            (fun after => (after.1, after.2.1)))) := by
  simp only [blackBigonStackFanStepProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    optionGetD_run,optionIsSome_run,optionSome_run,selectByBool_run,constant_run,blackBigonStackFanStepReadProgram_run]
  cases current with
  | none => rfl
  | some carry =>
    simp only [Option.bind_some]
    let receipt : BlackBigonStripReceipt := (command.1.1,carry.2.2,command.1.2.1,command.1.2.2,command.1.2.2+1)
    change (clock, (if (blackBigonSeamFanReplayProgram.run
        (clock, receipt, carry.1, carry.2.1, command.2)).isSome then _ else none)) = _
    cases blackBigonSeamFanReplayProgram.run (clock,receipt,carry.1,carry.2.1,command.2) <;> rfl

/-- The fold is total on encoded inputs. A measured run uses its
unary size allowance for the actual prefixes of the addressed tape. -/
def blackBigonStackFanFoldProgram := cappedThreadFold State_blackBigonStackFanFold Command blackBigonStackFanStepProgram (default,none)

attribute [local irreducible] blackBigonStackFanStepProgram

end SymPlGH.Record
