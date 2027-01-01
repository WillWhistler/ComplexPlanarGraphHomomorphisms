module

public import SymPlGH.Problem.Live.LiveHostSlotDirectory
public import SymPlGH.Problem.ArchivedHostPhysicalTrees
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedArcs

/-!
# Read both live host arcs at a black bigon

The original cut selects the two arcs. Their slot identifiers read
the live layout directory, and both contours use the same earlier
owner tapes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.SavedHostTree

abbrev BlackBigonLiveHostPostorders.Live := liveHostSlotDirectoryBits
open BlackBigonLiveHostPostorders
abbrev BlackBigonLiveHostPostorders.Archived := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev BlackBigonLiveHostPostorders.Readings := prodBitEncoding Archived Live
abbrev BlackBigonLiveHostPostorders.Cut := prodBitEncoding (prodBitEncoding fieldedCheckerboardStepBits natBitEncoding) boundHostRosterBits
abbrev BlackBigonLiveHostPostorders.Tape := listBitEncoding archivedHostTokenBits
abbrev BlackBigonLiveHostPostorders.History := listBitEncoding Tape
abbrev BlackBigonLiveHostPostorders.Word := boundHostWordBits
abbrev BlackBigonLiveHostPostorders.Arcs := prodBitEncoding Word Word
abbrev Output_blackBigonLiveHostPostorders := prodBitEncoding Tape Tape
/-- The bit encoding of pairs of `Readings` and `Cut`. -/
abbrev blackBigonLiveHostInputBits := prodBitEncoding Readings Cut

def expandLiveHostArcProgram :
    Program ((List (List ArchivedHostToken) × LiveHostSlotDirectory) × List BoundHostSlot) (List ArchivedHostToken)
      (prodBitEncoding (prodBitEncoding History Live) Word) Tape := by
  let state := prodBitEncoding History Live
  let held := projectFirst state Word
  let history := (projectFirst History Live).comp held
  let directory := (projectSecond History Live).comp held
  let slots := projectSecond state Word
  let localRow := liveHostArcInstructionsProgram.comp (directory.fanout slots)
  exact archivedHostExpandLocalRowProgram.comp (history.fanout localRow)

/-- The program reading both live host arcs at a black bigon. -/
def blackBigonLiveHostPostordersProgram :
    Program ((List (List ArchivedHostLocalInstruction) × LiveHostSlotDirectory) ×
      ((FieldedCheckerboardStep × ℕ) × List (List BoundHostSlot)))
      (List ArchivedHostToken × List ArchivedHostToken) blackBigonLiveHostInputBits Output_blackBigonLiveHostPostorders := by
  let readings := projectFirst Readings Cut
  let archived := archivedHostPostordersProgram.comp ((projectFirst Archived Live).comp readings)
  let directory := (projectSecond Archived Live).comp readings
  let state := prodBitEncoding History Live
  let arcs := blackBigonArchivedArcsProgram.comp (projectSecond Readings Cut)
  let shared := (archived.fanout directory).fanout arcs
  let keep := projectFirst state Arcs
  let cut := projectSecond state Arcs
  let first := expandLiveHostArcProgram.comp (keep.fanout ((projectFirst Word Word).comp cut))
  let last := expandLiveHostArcProgram.comp (keep.fanout ((projectSecond Word Word).comp cut))
  exact (first.fanout last).comp shared

end SymPlGH.Record
