module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.Degree.DegreeTwoCentreLayout
public import SymPlGH.Problem.Degree.DegreeTwoPaidWrappedReplay

/-!
# Read the M2 input from the shared checkerboard replay state

The centre uses the current root and decoder directories. The
same input carries the old archive, word and two path banks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_checkerboardReplayDegreeTwoInput := natBitEncoding
abbrev CheckerboardReplayDegreeTwoInput.Step := fieldedCheckerboardStepBits
open CheckerboardReplayDegreeTwoInput
abbrev State_checkerboardReplayDegreeTwoInput (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  checkerboardReplayStateBits G k
abbrev CheckerboardReplayDegreeTwoInput.Static := prodBitEncoding N_checkerboardReplayDegreeTwoInput N_checkerboardReplayDegreeTwoInput
abbrev CheckerboardReplayDegreeTwoInput.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayDegreeTwoInput := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayDegreeTwoInput.Layouts := liveHostSlotDirectoryBits
abbrev Roots_checkerboardReplayDegreeTwoInput := rootRosterBits
abbrev CheckerboardReplayDegreeTwoInput.Bound := boundHostStateBits
abbrev CheckerboardReplayDegreeTwoInput.Storage := hostOccurrenceStorageBits
abbrev Path_checkerboardReplayDegreeTwoInput := decoderStripPathsBits
abbrev CheckerboardReplayDegreeTwoInput.Names := listBitEncoding N_checkerboardReplayDegreeTwoInput
abbrev CheckerboardReplayDegreeTwoInput.Handles := prodBitEncoding addressedWordBits Names
abbrev CheckerboardReplayDegreeTwoInput.Strips := prodBitEncoding Path_checkerboardReplayDegreeTwoInput Names
abbrev CheckerboardReplayDegreeTwoInput.Results (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  listBitEncoding (checkerboardReplayPaymentBits G k)

set_option maxRecDepth 2450 in
/-- The numbered M2 writer uses the centre and archives of this
one input state. No separate layout row enters the replay. -/
def checkerboardDegreeTwoInputProgram :
    Program (CheckerboardReplayState G k × FieldedCheckerboardStep) DegreeTwoPaidWrappedReplayInput
      (prodBitEncoding (State_checkerboardReplayDegreeTwoInput G k) Step) degreeTwoPaidWrappedReplayInputBits := by
  let input := prodBitEncoding (State_checkerboardReplayDegreeTwoInput G k) Step
  let state := projectFirst (State_checkerboardReplayDegreeTwoInput G k) Step
  let step := projectSecond (State_checkerboardReplayDegreeTwoInput G k) Step
  let data := prodBitEncoding checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Results G k))
  let fixed := (projectFirst Static data).comp state
  let old := (projectSecond Static data).comp state
  let host := (projectFirst checkerboardReplayHostsBits
      (prodBitEncoding checkerboardReplayWordsBits (Results G k))).comp old
  let words := (projectFirst checkerboardReplayWordsBits (Results G k)).comp
    ((projectSecond checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Results G k))).comp old)
  let graph := (projectFirst (prodBitEncoding Roots_checkerboardReplayDegreeTwoInput Bound)
      (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp host
  let archive := (projectFirst checkerboardReplayArchivesBits Layouts).comp
    ((projectSecond (prodBitEncoding Roots_checkerboardReplayDegreeTwoInput Bound) (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp host)
  let roots := (projectFirst Roots_checkerboardReplayDegreeTwoInput Bound).comp graph
  let bound := (projectSecond Roots_checkerboardReplayDegreeTwoInput Bound).comp graph
  let fringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp
    ((projectFirst Storage boundHostRosterBits).comp bound)
  let raw := (projectFirst Raw (prodBitEncoding Rows_checkerboardReplayDegreeTwoInput Rows_checkerboardReplayDegreeTwoInput)).comp archive
  let projected := (projectSecond Raw (prodBitEncoding Rows_checkerboardReplayDegreeTwoInput Rows_checkerboardReplayDegreeTwoInput)).comp archive
  let carry := (projectFirst blackBigonStackFanCarryBits Path_checkerboardReplayDegreeTwoInput).comp words
  let handles := (projectFirst Handles Strips).comp carry
  let paths := (projectFirst Path_checkerboardReplayDegreeTwoInput Names).comp ((projectSecond Handles Strips).comp carry)
  let registry := (projectSecond Path_checkerboardReplayDegreeTwoInput Names).comp ((projectSecond Handles Strips).comp carry)
  let outer := (projectSecond blackBigonStackFanCarryBits Path_checkerboardReplayDegreeTwoInput).comp words
  let centre := degreeTwoCentreLayoutProgram.comp ((step.fanout ((projectFirst N_checkerboardReplayDegreeTwoInput N_checkerboardReplayDegreeTwoInput).comp fixed)).fanout
    ((roots.fanout fringe).fanout (paths.fanout outer)))
  let archiveRequest := ((step.fanout projected).fanout (raw.fanout centre)).fanout
    (constant input (listBitEncoding unitBitEncoding) [])
  let table := ((projectFirst addressedWordBits Names).comp handles).fanout (((projectSecond N_checkerboardReplayDegreeTwoInput N_checkerboardReplayDegreeTwoInput).comp fixed).fanout
      registry)
  let archiveState := bound.fanout (table.fanout (roots.fanout paths))
  exact (archiveRequest.fanout archiveState).fanout (((projectSecond addressedWordBits Names).comp handles).fanout
      outer)

attribute [local irreducible] degreeTwoCentreLayoutProgram

end SymPlGH.Record
