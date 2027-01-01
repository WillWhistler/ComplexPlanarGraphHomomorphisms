module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldFans
public import SymPlGH.Problem.OpenFoldedArchiveLayouts
public import SymPlGH.Problem.OpenFoldedInteriorArchive
public import SymPlGH.Problem.OpenFoldedSavedLoop

/-!
# Save the host and write the loop at the shared open fold

The actual stem replay supplies the two COPY layouts and the
final word table. The newly written host address supplies Y,
which stays available independently of the whole loop VY.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_checkerboardReplayOpenFoldHost := natBitEncoding
abbrev CheckerboardReplayOpenFoldHost.Names := listBitEncoding N_checkerboardReplayOpenFoldHost
open CheckerboardReplayOpenFoldHost
abbrev CheckerboardReplayOpenFoldHost.Step := fieldedCheckerboardStepBits
abbrev Roots_checkerboardReplayOpenFoldHost := rootRosterBits
abbrev CheckerboardReplayOpenFoldHost.Bound := boundHostStateBits
abbrev CheckerboardReplayOpenFoldHost.Storage := hostOccurrenceStorageBits
abbrev CheckerboardReplayOpenFoldHost.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev CheckerboardReplayOpenFoldHost.Projected := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayOpenFoldHost.Banks := prodBitEncoding Raw Projected
abbrev CheckerboardReplayOpenFoldHost.Archived := prodBitEncoding N_checkerboardReplayOpenFoldHost Banks
abbrev CheckerboardReplayOpenFoldHost.Dir := liveHostSlotDirectoryBits
abbrev Path_checkerboardReplayOpenFoldHost := decoderStripPathsBits
abbrev CheckerboardReplayOpenFoldHost.Carry := blackBigonStackFanCarryBits
abbrev CheckerboardReplayOpenFoldHost.Arc := degreeTwoWrappedArcsOutputBits
abbrev CheckerboardReplayOpenFoldHost.Tape := listBitEncoding projectedHostTokenBits
abbrev StepLayout := foldedWhiteArchiveLayoutsInputBits
abbrev CheckerboardReplayOpenFoldHost.Layout := archivedHostLocalSlotBits
abbrev Context_checkerboardReplayOpenFoldHost := prodBitEncoding StepLayout Tape
abbrev CheckerboardReplayOpenFoldHost.Thread := blackBigonStackFanThreadBits
abbrev CheckerboardReplayOpenFoldHost.Fan := blackBigonStackFanOuterStateBits
abbrev CheckerboardReplayOpenFoldHost.Words := prodBitEncoding addressedWordBits Names
abbrev CheckerboardReplayOpenFoldHost.Paths := prodBitEncoding Path_checkerboardReplayOpenFoldHost Names
abbrev CheckerboardReplayOpenFoldHost.Both := prodBitEncoding Fan Fan
abbrev CheckerboardReplayOpenFoldHost.Fans := prodBitEncoding Arc Both
abbrev CheckerboardReplayOpenFoldHost.Stored := prodBitEncoding Banks (prodBitEncoding N_checkerboardReplayOpenFoldHost Carry)
abbrev Input_checkerboardReplayOpenFoldHost := prodBitEncoding Context_checkerboardReplayOpenFoldHost Stored
abbrev Output_checkerboardReplayOpenFoldHost := prodBitEncoding Archived foldedWhiteLoopWordsBits

abbrev OpenFoldArchiveBanks :=
  List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)

/-- The prepared host of a folded white loop. -/
abbrev FoldedWhitePreparedHost :=
  (ℕ × OpenFoldArchiveBanks) × FoldedWhiteLoopWords

/-- The output of the open-fold host writer. -/
abbrev CheckerboardOpenFoldHostOutput := CheckerboardOpenFoldFansOutput × FoldedWhitePreparedHost

abbrev FoldedWhiteHostInput :=
  (FoldedWhiteArchiveLayoutsInput × List ProjectedHostToken) × (OpenFoldArchiveBanks × (ℕ × BlackBigonStackFanCarry))

/-- The two physical layouts and the inside arc make one saved
owner. Its exact index and the cleared original entry word form
the new loop. -/
def foldedWhiteHostFromFansProgram : Program FoldedWhiteHostInput FoldedWhitePreparedHost Input_checkerboardReplayOpenFoldHost Output_checkerboardReplayOpenFoldHost := by
  let context := projectFirst Context_checkerboardReplayOpenFoldHost Stored
  let history := projectSecond Context_checkerboardReplayOpenFoldHost Stored
  let layout := (projectFirst StepLayout Tape).comp context
  let step := (projectFirst Step N_checkerboardReplayOpenFoldHost).comp
    ((projectFirst (prodBitEncoding Step N_checkerboardReplayOpenFoldHost) _).comp layout)
  let slots := foldedWhiteArchiveLayoutsProgram.comp layout
  let tip := (projectFirst Layout Layout).comp slots
  let inside := (projectSecond StepLayout Tape).comp context
  let moved := (projectSecond Layout Layout).comp slots
  let banks := (projectFirst Banks (prodBitEncoding N_checkerboardReplayOpenFoldHost Carry)).comp history
  let saved := foldedWhiteInteriorArchiveProgram.comp (banks.fanout ((tip.fanout inside).fanout moved))
  let owner := (projectFirst N_checkerboardReplayOpenFoldHost Banks).comp saved
  let rows := (projectFirst Raw Projected).comp ((projectSecond N_checkerboardReplayOpenFoldHost Banks).comp saved)
  let data := (projectSecond Banks (prodBitEncoding N_checkerboardReplayOpenFoldHost Carry)).comp history
  let empty := (projectFirst N_checkerboardReplayOpenFoldHost Carry).comp data
  let carry := (projectSecond N_checkerboardReplayOpenFoldHost Carry).comp data
  let words := (projectFirst Words Paths).comp carry
  let registry := (projectSecond Path_checkerboardReplayOpenFoldHost Names).comp ((projectSecond Words Paths).comp carry)
  let archived := (rows.fanout owner).fanout (((projectFirst addressedWordBits Names).comp words).fanout
      (empty.fanout registry))
  let loop := foldedWhiteSavedLoopWordsProgram.comp (step.fanout
      (((projectSecond addressedWordBits Names).comp words).fanout archived))
  exact saved.fanout loop

attribute [local irreducible] foldedWhiteHostFromFansProgram foldedWhiteInteriorArchiveProgram
    savedHostArchiveWordProgram

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev CheckerboardReplayOpenFoldHost.Payments (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  listBitEncoding (checkerboardReplayPaymentBits G k)
abbrev State_checkerboardReplayOpenFoldHost (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  checkerboardReplayStateBits G k
abbrev Request_checkerboardReplayOpenFoldHost (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (State_checkerboardReplayOpenFoldHost G k) Step

set_option maxRecDepth 2550 in
def prepareOpenFoldHostProgram :
    Program (CheckerboardOpenFoldFansOutput × (CheckerboardReplayState G k × FieldedCheckerboardStep))
      FoldedWhitePreparedHost (prodBitEncoding Fans (Request_checkerboardReplayOpenFoldHost G k)) Output_checkerboardReplayOpenFoldHost := by
  let fromFan := projectFirst Fans (Request_checkerboardReplayOpenFoldHost G k)
  let original := projectSecond Fans (Request_checkerboardReplayOpenFoldHost G k)
  let pair := (projectSecond Arc Both).comp fromFan
  let first := (projectFirst Fan Fan).comp pair
  let last := (projectSecond Fan Fan).comp pair
  let read := (optionGetD Carry (([],[]),([],[]),[])).comp
    ((projectSecond copyFanClockBits (optionBitEncoding Carry)).comp (projectFirst Thread Path_checkerboardReplayOpenFoldHost))
  let entryPaths := ((projectFirst Path_checkerboardReplayOpenFoldHost Names).comp (projectSecond Words Paths)).comp (read.comp first)
  let finish := read.comp last
  let exitPaths := (((projectFirst Path_checkerboardReplayOpenFoldHost Names).comp (projectSecond Words Paths)).comp finish).fanout
    ((projectSecond Thread Path_checkerboardReplayOpenFoldHost).comp last)
  let state := (projectFirst (State_checkerboardReplayOpenFoldHost G k) Step).comp original
  let step := (projectSecond (State_checkerboardReplayOpenFoldHost G k) Step).comp original
  let data := prodBitEncoding checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Payments G k))
  let addresses := (projectFirst (prodBitEncoding N_checkerboardReplayOpenFoldHost N_checkerboardReplayOpenFoldHost) data).comp state
  let hosts := (projectFirst checkerboardReplayHostsBits
      (prodBitEncoding checkerboardReplayWordsBits (Payments G k))).comp
    ((projectSecond (prodBitEncoding N_checkerboardReplayOpenFoldHost N_checkerboardReplayOpenFoldHost) data).comp state)
  let roster := (projectFirst (prodBitEncoding Roots_checkerboardReplayOpenFoldHost Bound)
      (prodBitEncoding checkerboardReplayArchivesBits Dir)).comp hosts
  let roots := (projectFirst Roots_checkerboardReplayOpenFoldHost Bound).comp roster
  let storage := (projectFirst Storage boundHostRosterBits).comp ((projectSecond Roots_checkerboardReplayOpenFoldHost Bound).comp roster)
  let fringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let layout := (step.fanout ((projectFirst N_checkerboardReplayOpenFoldHost N_checkerboardReplayOpenFoldHost).comp addresses)).fanout
    ((roots.fanout fringe).fanout (entryPaths.fanout exitPaths))
  let body := (projectSecond N_checkerboardReplayOpenFoldHost (prodBitEncoding projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape))).comp
    ((projectFirst Arc Both).comp fromFan)
  let inside := (projectSecond Tape Tape).comp
    ((projectSecond projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)).comp body)
  let archives := (projectFirst checkerboardReplayArchivesBits Dir).comp
    ((projectSecond (prodBitEncoding Roots_checkerboardReplayOpenFoldHost Bound) (prodBitEncoding checkerboardReplayArchivesBits Dir)).comp hosts)
  let saved := ((projectFirst Raw (prodBitEncoding Projected Projected)).comp archives).fanout
    ((projectFirst Projected Projected).comp ((projectSecond Raw (prodBitEncoding Projected Projected)).comp archives))
  exact foldedWhiteHostFromFansProgram.comp ((layout.fanout inside).fanout
    (saved.fanout (((projectSecond N_checkerboardReplayOpenFoldHost N_checkerboardReplayOpenFoldHost).comp addresses).fanout finish)))

set_option maxRecDepth 2550 in
/-- Both original stem phases are retained as the evidence for
the host and loop written from the shared state. -/
def checkerboardOpenFoldHostProgram : Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
    (Option CheckerboardOpenFoldHostOutput) (Request_checkerboardReplayOpenFoldHost G k) (optionBitEncoding (prodBitEncoding Fans Output_checkerboardReplayOpenFoldHost)) :=
  (mapOptionWithRetained (prepareOpenFoldHostProgram (G := G) (k := k)) ((0,([],[],[],[]),[],[]),default,default)).comp
    ((checkerboardOpenFoldFansProgram (G := G) (k := k)).fanout (Program.identity (Request_checkerboardReplayOpenFoldHost G k)))

attribute [local irreducible] checkerboardOpenFoldFansProgram

end SymPlGH.Record
