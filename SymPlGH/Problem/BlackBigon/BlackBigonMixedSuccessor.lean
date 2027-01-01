module

public import SymPlGH.Problem.BlackBigon.BlackBigonLiveHostRetirement
public import SymPlGH.Problem.Live.LiveCornerLayoutRefresh
public import SymPlGH.Problem.Numbered.NumberedRootShoreProgram

/-!
# Write the two paid black-bigon decoders into the live state

The host replay spends the selected host's original slot words. Only
the newly grouped roots enter the persistent binding directory. The
prior group calculations share the word DAG with the new roots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonMixedSuccessor := natBitEncoding
abbrev Names_blackBigonMixedSuccessor := listBitEncoding N_blackBigonMixedSuccessor
abbrev BlackBigonBlackBigonMixedSuccessor.Tags := listBitEncoding boolBitEncoding
open BlackBigonBlackBigonMixedSuccessor
abbrev Pair_blackBigonMixedSuccessor := prodBitEncoding N_blackBigonMixedSuccessor N_blackBigonMixedSuccessor
abbrev BlackBigonBlackBigonMixedSuccessor.Step := fieldedCheckerboardStepBits
abbrev BlackBigonBlackBigonMixedSuccessor.Clock := prodBitEncoding Step N_blackBigonMixedSuccessor
abbrev Roots_blackBigonMixedSuccessor := rootRosterBits
abbrev State_blackBigonMixedSuccessor := boundHostStateBits
abbrev Stores := hostOccurrenceStorageBits
abbrev BlackBigonBlackBigonMixedSuccessor.Hosts := boundHostRosterBits
abbrev BlackBigonBlackBigonMixedSuccessor.Layouts := liveHostSlotDirectoryBits
abbrev BlackBigonBlackBigonMixedSuccessor.Archive := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev BlackBigonBlackBigonMixedSuccessor.Readings := prodBitEncoding Archive Layouts
abbrev BlackBigonBlackBigonMixedSuccessor.Mount := prodBitEncoding groupedWordStateBits Names_blackBigonMixedSuccessor
abbrev BlackBigonBlackBigonMixedSuccessor.Paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits

/-- The input of the mixed successor writer. -/
abbrev BlackBigonMixedSuccessorInput :=
  ((GroupedWordState × List ℕ) × (RootRoster × BoundHostState)) ×
    (((List (List ArchivedHostLocalInstruction) × LiveHostSlotDirectory) × (FieldedCheckerboardStep × ℕ)) ×
      (DecoderStripPaths × DecoderStripPaths))

/-- The bit encoding of `BlackBigonMixedSuccessorInput`. -/
abbrev blackBigonMixedSuccessorInputBits : BitEncoding BlackBigonMixedSuccessorInput :=
  prodBitEncoding (prodBitEncoding Mount (prodBitEncoding Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor))
    (prodBitEncoding (prodBitEncoding Readings Clock) Paths)

/-- The mixed successor state. -/
abbrev BlackBigonMixedSuccessor := (AddressedWord × (RootRoster × BoundHostState)) × LiveHostSlotDirectory

/-- The bit encoding of `BlackBigonMixedSuccessor`. -/
abbrev blackBigonMixedSuccessorBits : BitEncoding BlackBigonMixedSuccessor :=
  prodBitEncoding (prodBitEncoding addressedWordBits (prodBitEncoding Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor)) Layouts

/-- Feed the same selected host and binding directory to the paid
replay and the original-socket grafts. The paths are the measured
successor paths, from each decoder and from each corner stem. -/
def blackBigonMixedSuccessorProgram :
    Program BlackBigonMixedSuccessorInput BlackBigonMixedSuccessor
      blackBigonMixedSuccessorInputBits blackBigonMixedSuccessorBits := by
  let old := projectFirst (prodBitEncoding Mount (prodBitEncoding Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor))
    (prodBitEncoding (prodBitEncoding Readings Clock) Paths)
  let move := projectSecond (prodBitEncoding Mount (prodBitEncoding Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor))
    (prodBitEncoding (prodBitEncoding Readings Clock) Paths)
  let numbered := (projectSecond Mount (prodBitEncoding Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor)).comp old
  let state := (projectSecond Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor).comp numbered
  let storage := (projectFirst Stores Hosts).comp state
  let bindings := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let handles := (projectFirst Names_blackBigonMixedSuccessor Tags).comp bindings
  let tags := (projectSecond Names_blackBigonMixedSuccessor Tags).comp bindings
  let saved := (projectSecond rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let reads := (projectFirst (prodBitEncoding Readings Clock) Paths).comp move
  let readings := (projectFirst Readings Clock).comp reads
  let clock := (projectSecond Readings Clock).comp reads
  let step := (projectFirst Step N_blackBigonMixedSuccessor).comp clock
  let mounted := (projectFirst Mount (prodBitEncoding Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor)).comp old
  let word := (projectFirst groupedWordStateBits Names_blackBigonMixedSuccessor).comp mounted
  let strips := (projectSecond groupedWordStateBits Names_blackBigonMixedSuccessor).comp mounted
  let replay := blackBigonLiveHostReplayRetireProgram.comp
    ((word.fanout (handles.fanout strips)).fanout (readings.fanout (clock.fanout state)))
  let grouped := (projectFirst sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)).comp
    ((projectFirst (prodBitEncoding sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)) State_blackBigonMixedSuccessor).comp
        replay)
  let groups := (projectFirst (prodBitEncoding addressedWordBits Pair_blackBigonMixedSuccessor) Names_blackBigonMixedSuccessor).comp grouped
  let roots := (projectFirst Roots_blackBigonMixedSuccessor State_blackBigonMixedSuccessor).comp numbered
  let graft := blackBigonRootGraftProgram.comp
    ((step.fanout roots).fanout (((projectSecond addressedWordBits Pair_blackBigonMixedSuccessor).comp groups).fanout handles))
  let nextRoots := (projectFirst Roots_blackBigonMixedSuccessor Names_blackBigonMixedSuccessor).comp graft
  let nextWords := (projectSecond Roots_blackBigonMixedSuccessor Names_blackBigonMixedSuccessor).comp graft
  let nextTags := (appendFramedList boolBitEncoding).comp
    (tags.fanout (constant blackBigonMixedSuccessorInputBits Tags [false,true]))
  let fringe := nextWords.fanout nextTags
  let kept := (projectSecond Stores Hosts).comp
    ((projectSecond (prodBitEncoding sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits))
        State_blackBigonMixedSuccessor).comp replay)
  let nextState := (fringe.fanout saved).fanout kept
  let layout := (projectSecond Archive Layouts).comp readings
  let paths := (projectSecond (prodBitEncoding Readings Clock) Paths).comp move
  let context := (nextRoots.fanout fringe).fanout paths
  let current := (flattenFramedList boundHostSlotBits).comp kept
  let nextLayout := liveCornerLayoutRefreshProgram.comp (context.fanout (current.fanout layout))
  exact (((projectFirst addressedWordBits Pair_blackBigonMixedSuccessor).comp groups).fanout (nextRoots.fanout nextState)).fanout nextLayout

attribute [local irreducible] blackBigonLiveHostReplayRetireProgram liveCornerLayoutRefreshProgram

end SymPlGH.Record
