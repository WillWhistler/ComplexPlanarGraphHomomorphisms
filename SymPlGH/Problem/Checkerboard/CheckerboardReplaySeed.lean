module

public import SymPlGH.Problem.Numbered.NumberedRootRosterDistinct
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.Initial.InitialProjectedHostRows
public import SymPlGH.Problem.Initial.InitialLiveHostLayouts
public import SymPlGH.Problem.Numbered.NumberedRootShoreReads

/-!
# Seed the common state from the original checkerboard

The clock-zero entrance, live host layouts and projected rows
use the original dart numbers. Every live corner starts with the
empty word and both strip path banks are empty.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev Input_checkerboardReplaySeed := FieldedNonzeroConnectedInput D.residuePalette
abbrev SourceBits_checkerboardReplaySeed := fieldedNonzeroConnectedInputBits D.residuePalette
abbrev CheckerboardReplaySeed.graph (x : Input_checkerboardReplaySeed D) := x.val.val.val.val.graph
open CheckerboardReplaySeed
abbrev CheckerboardReplaySeed.source (x : Input_checkerboardReplaySeed D) := publicBlockFaceMap (graph D x)
private abbrev trace (x : Input_checkerboardReplaySeed D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
abbrev N_checkerboardReplaySeed := natBitEncoding
abbrev CheckerboardReplaySeed.Names := listBitEncoding N_checkerboardReplaySeed
abbrev Row_checkerboardReplaySeed := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_checkerboardReplaySeed := listBitEncoding Row_checkerboardReplaySeed
abbrev Raw_checkerboardReplaySeed := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev CheckerboardReplaySeed.Paths := decoderStripPathsBits

/-- The original numbered roots, words and host rows are the
same clock-zero banks used by the move programs. -/
def initialCheckerboardReplayState (x : Input_checkerboardReplaySeed D) : CheckerboardReplayState G k :=
  let entrance := (framedCheckerboardReplayEntranceProgram D).run x
  let bound := (framedInitialBoundHostStateProgram D).run x
  let projected := (framedInitialProjectedHostRowsProgram D).run x
  let layouts := (framedInitialLiveHostLayoutsProgram D).run x
  let paths : DecoderStripPaths := ([],[])
  let carry : BlackBigonStackFanCarry :=
    ((entrance.2.2,List.replicate (source D x).dartCount 0),(paths,[]))
  let fixed := ((publicNegativeRoster (graph D x)).length, (0 : ℕ))
  (fixed,((entrance.1.1,bound),(([],[],projected),layouts)),(carry,paths),[])

/-- Supply the seed of the costed chronological fold. -/
def framedInitialCheckerboardReplayStateProgram :
    Program (Input_checkerboardReplaySeed D) (Option (CheckerboardReplayState G k)) (SourceBits_checkerboardReplaySeed D)
      (optionBitEncoding (checkerboardReplayStateBits G k)) := by
  let Y := SourceBits_checkerboardReplaySeed D
  let Flags := listBitEncoding checkerboardSocketPairBits
  let OldHosts := listBitEncoding (listBitEncoding (sumBitEncoding checkerboardSocketPairBits N_checkerboardReplaySeed))
  let Head := prodBitEncoding rootRosterBits Flags
  let Body := prodBitEncoding OldHosts addressedWordBits
  let entrance := framedCheckerboardReplayEntranceProgram D
  let root := (projectFirst rootRosterBits Flags).comp ((projectFirst Head Body).comp entrance)
  let table := (projectSecond OldHosts addressedWordBits).comp ((projectSecond Head Body).comp entrance)
  let seed := fieldedNonzeroConnectedSeedProgram D.residuePalette
  let numbered := (seededCheckerboardMapProgram.restrictInput
      (predicate := HasEvenCheckerboardLaw D.residuePalette)).comp seed
  let map := (projectFirst checkerboardMapBits N_checkerboardReplaySeed).comp numbered
  let negative := (lengthFramedList N_checkerboardReplaySeed).comp (numberedCheckerboardNegativeRosterProgram.comp map)
  let corners := (mapFramedList (constant N_checkerboardReplaySeed N_checkerboardReplaySeed 0)).comp ((projectFirst Names Names).comp map)
  let paths := constant Y Paths (([],[]) : DecoderStripPaths)
  let registry := constant Y Names []
  let words := ((table.fanout corners).fanout (paths.fanout registry)).fanout paths
  let roots := root.fanout (framedInitialBoundHostStateProgram D)
  let emptyArchives := (constant Y Raw_checkerboardReplaySeed []).fanout ((constant Y Rows_checkerboardReplaySeed []).fanout
      (framedInitialProjectedHostRowsProgram D))
  let hosts := roots.fanout (emptyArchives.fanout (framedInitialLiveHostLayoutsProgram D))
  let payment := listBitEncoding (checkerboardReplayPaymentBits G k)
  let state := (negative.fanout (constant Y N_checkerboardReplaySeed 0)).fanout (hosts.fanout (words.fanout (constant Y payment [])))
  exact (optionSome (checkerboardReplayStateBits G k)).comp state

attribute [local irreducible] framedCheckerboardReplayEntranceProgram
  framedInitialBoundHostStateProgram framedInitialProjectedHostRowsProgram
  framedInitialLiveHostLayoutsProgram fieldedNonzeroConnectedSeedProgram seededCheckerboardMapProgram

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
