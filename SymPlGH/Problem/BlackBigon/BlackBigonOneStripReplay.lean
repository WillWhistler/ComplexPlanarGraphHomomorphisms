module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripPlacedTape
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedReplay

/-!
# Replay the black-bigon groups with one shared strip seam

The normalized host tape goes through the left-based
grouping. Its record retains the source strip and both visits
to the same paid word for the open colour comparison.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonOneStripReplay := natBitEncoding
abbrev Names_blackBigonOneStripReplay := listBitEncoding N_blackBigonOneStripReplay
abbrev BlackBigonOneStripReplay.Step := fieldedCheckerboardStepBits
open BlackBigonOneStripReplay
abbrev BlackBigonOneStripReplay.Tape := listBitEncoding projectedHostTokenBits
abbrev BlackBigonOneStripReplay.Mark := liveHostProjectorMarkBits
abbrev AtMark := prodBitEncoding Mark Tape
abbrev BlackBigonOneStripReplay.Host := prodBitEncoding Step AtMark
abbrev BlackBigonOneStripReplay.Words := prodBitEncoding groupedWordStateBits (prodBitEncoding Names_blackBigonOneStripReplay Names_blackBigonOneStripReplay)
abbrev Input_blackBigonOneStripReplay := prodBitEncoding Words Host
abbrev BlackBigonOneStripReplay.Locations := prodBitEncoding N_blackBigonOneStripReplay (prodBitEncoding N_blackBigonOneStripReplay N_blackBigonOneStripReplay)
abbrev BlackBigonOneStripReplay.Opened := prodBitEncoding Names_blackBigonOneStripReplay (prodBitEncoding Tape Locations)
abbrev Group_blackBigonOneStripReplay := prodBitEncoding sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)
abbrev Output_blackBigonOneStripReplay := prodBitEncoding Group_blackBigonOneStripReplay (prodBitEncoding Names_blackBigonOneStripReplay Locations)

/-- The input of the one-strip replay. -/
abbrev BlackBigonOneStripReplayInput := (GroupedWordState × (List ℕ × List ℕ)) ×
  (FieldedCheckerboardStep × (LiveHostProjectorMark × List ProjectedHostToken))

/-- The output of the one-strip replay. -/
abbrev BlackBigonOneStripReplayOutput := BlackBigonProjectedReplayOutput × (List ℕ × (ℕ × (ℕ × ℕ)))

/-- The exact same numeric grouping is used for every coordinate
of the two seam cuts. It emits the two original shore handles. -/
def blackBigonOneStripReplayProgram : Program BlackBigonOneStripReplayInput
    (Option BlackBigonOneStripReplayOutput) Input_blackBigonOneStripReplay (optionBitEncoding Output_blackBigonOneStripReplay) := by
  let words := projectFirst Words Host
  let host := projectSecond Words Host
  let indices := (projectSecond groupedWordStateBits (prodBitEncoding Names_blackBigonOneStripReplay Names_blackBigonOneStripReplay)).comp words
  let old := (projectSecond Names_blackBigonOneStripReplay Names_blackBigonOneStripReplay).comp indices
  let opened := blackBigonOneStripPlacedTapeProgram.comp (((projectSecond Step AtMark).comp host).fanout old)
  let row := (optionGetD Opened ([],[],0,0,0)).comp opened
  let registry := (projectFirst Names_blackBigonOneStripReplay (prodBitEncoding Tape Locations)).comp row
  let tape := (projectFirst Tape Locations).comp ((projectSecond Names_blackBigonOneStripReplay (prodBitEncoding Tape Locations)).comp row)
  let locations := (projectSecond Tape Locations).comp ((projectSecond Names_blackBigonOneStripReplay (prodBitEncoding Tape Locations)).comp row)
  let source := (projectFirst groupedWordStateBits (prodBitEncoding Names_blackBigonOneStripReplay Names_blackBigonOneStripReplay)).comp words
  let roots := (projectFirst Names_blackBigonOneStripReplay Names_blackBigonOneStripReplay).comp indices
  let step := (projectFirst Step AtMark).comp host
  let grouped := leftBasedBlackBigonProjectedReplayProgram.comp
    ((source.fanout (roots.fanout registry)).fanout (step.fanout tape))
  let pair := registry.fanout locations
  let combine := ((optionSome Output_blackBigonOneStripReplay).comp (((optionGetD Group_blackBigonOneStripReplay ((([],0,0),[]),[])).comp grouped).fanout pair))
  let fits := (ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding) boolBitEncoding
      (fun p => p.1 && p.2)).comp
    (((optionIsSome Opened).comp opened).fanout ((optionIsSome Group_blackBigonOneStripReplay).comp grouped))
  let out := optionBitEncoding Output_blackBigonOneStripReplay
  exact (selectByBool out).comp (fits.fanout (combine.fanout (constant Input_blackBigonOneStripReplay out none)))

attribute [local irreducible] leftBasedBlackBigonProjectedReplayProgram blackBigonOneStripPlacedTapeProgram

end SymPlGH.Record
