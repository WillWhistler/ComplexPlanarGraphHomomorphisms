module

public import SymPlGH.Problem.BlackBigon.BlackBigonLiveHostPostorders
public import SymPlGH.Problem.BlackBigon.BlackBigonLeftBasedHost

/-!
# Replay the black bigon on its live cut

The numbered move selects and opens the original host. The two
resolved contours feed the paid replay, the two grouped roots,
and the inverse crossings at the original right corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonLiveHostReplay := natBitEncoding
abbrev BlackBigonLiveHostReplay.Step := fieldedCheckerboardStepBits
open BlackBigonLiveHostReplay
abbrev BlackBigonLiveHostReplay.Layout := archivedHostLocalSlotBits
abbrev BlackBigonLiveHostReplay.Archive := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev BlackBigonLiveHostReplay.Live := prodBitEncoding (listBitEncoding boundHostSlotBits) (listBitEncoding Layout)
abbrev BlackBigonLiveHostReplay.Readings := prodBitEncoding Archive Live
abbrev BlackBigonLiveHostReplay.Hosts := boundHostRosterBits
abbrev BlackBigonLiveHostReplay.Control := prodBitEncoding Step N_blackBigonLiveHostReplay
abbrev BlackBigonLiveHostReplay.Cut := prodBitEncoding Control Hosts
abbrev BlackBigonLiveHostReplay.WordState := prodBitEncoding groupedWordStateBits
  (prodBitEncoding (listBitEncoding N_blackBigonLiveHostReplay) (listBitEncoding N_blackBigonLiveHostReplay))
abbrev Input_blackBigonLiveHostReplay := prodBitEncoding WordState blackBigonLiveHostInputBits
abbrev Output_blackBigonLiveHostReplay := prodBitEncoding sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)

/-- The program replaying the black bigon on its live cut. -/
def leftBasedBlackBigonLiveHostReplayProgram :
    Program ((GroupedWordState × (List ℕ × List ℕ)) ×
      ((List (List ArchivedHostLocalInstruction) × LiveHostSlotDirectory) ×
        ((FieldedCheckerboardStep × ℕ) × List (List BoundHostSlot))))
      (((AddressedWord × (ℕ × ℕ)) × List ℕ) × List ArchivedHostLeafPath) Input_blackBigonLiveHostReplay Output_blackBigonLiveHostReplay := by
  let words := projectFirst WordState blackBigonLiveHostInputBits
  let live := projectSecond WordState blackBigonLiveHostInputBits
  let cut := (projectSecond Readings Cut).comp live
  let step := (projectFirst Step N_blackBigonLiveHostReplay).comp ((projectFirst Control Hosts).comp cut)
  let arcs := blackBigonLiveHostPostordersProgram.comp live
  exact leftBasedBlackBigonReplayProgram.comp (words.fanout (step.fanout arcs))

end SymPlGH.Record
