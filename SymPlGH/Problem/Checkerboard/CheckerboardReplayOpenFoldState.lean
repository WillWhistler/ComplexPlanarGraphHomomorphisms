module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldSuccessor
public import SymPlGH.Problem.OpenFoldedRootLayouts

/-!
# Install the open fold on the numbered replay

The two stem fans, saved host, and paid decoder share one successor.
Its word table and root directory refer to the same fresh leaf.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_checkerboardReplayOpenFoldState := natBitEncoding
abbrev CheckerboardReplayOpenFoldState.Names := listBitEncoding N_checkerboardReplayOpenFoldState
open CheckerboardReplayOpenFoldState
abbrev CheckerboardReplayOpenFoldState.Step := fieldedCheckerboardStepBits
abbrev CheckerboardReplayOpenFoldState.Bound := boundHostStateBits
abbrev Roots_checkerboardReplayOpenFoldState := rootRosterBits
abbrev CheckerboardReplayOpenFoldState.Storage := hostOccurrenceStorageBits
abbrev CheckerboardReplayOpenFoldState.Layouts := liveHostSlotDirectoryBits
abbrev Path_checkerboardReplayOpenFoldState := decoderStripPathsBits
abbrev CheckerboardReplayOpenFoldState.Carry := blackBigonStackFanCarryBits
abbrev CheckerboardReplayOpenFoldState.Thread := blackBigonStackFanThreadBits
abbrev CheckerboardReplayOpenFoldState.Fan := blackBigonStackFanOuterStateBits
abbrev CheckerboardReplayOpenFoldState.Words := prodBitEncoding addressedWordBits Names
abbrev CheckerboardReplayOpenFoldState.Registry := prodBitEncoding Path_checkerboardReplayOpenFoldState Names
abbrev CheckerboardReplayOpenFoldState.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayOpenFoldState := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayOpenFoldState.Saved := prodBitEncoding N_checkerboardReplayOpenFoldState (prodBitEncoding Raw Rows_checkerboardReplayOpenFoldState)
abbrev CheckerboardReplayOpenFoldState.ClockResult := prodBitEncoding degreeTwoWrappedArcsOutputBits (prodBitEncoding Fan Fan)
abbrev CheckerboardReplayOpenFoldState.Body := prodBitEncoding Saved foldedWhiteLoopWordsBits
abbrev CheckerboardReplayOpenFoldState.Host := prodBitEncoding ClockResult Body
abbrev Prepared_checkerboardReplayOpenFoldState := prodBitEncoding Host (prodBitEncoding Bound Rows_checkerboardReplayOpenFoldState)
abbrev Issued_checkerboardReplayOpenFoldState := prodBitEncoding addressedWordBits N_checkerboardReplayOpenFoldState
local notation "State" => checkerboardReplayStateBits G k
local notation "Payments" => listBitEncoding (checkerboardReplayPaymentBits G k)
abbrev Context_checkerboardReplayOpenFoldState (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) Step) (prodBitEncoding Prepared_checkerboardReplayOpenFoldState Issued_checkerboardReplayOpenFoldState)

/-- The input of the open-fold state writer. -/
abbrev CheckerboardOpenFoldStateInput (G : Type) [CommGroup G] (k : ℕ) :=
  (CheckerboardReplayState G k × FieldedCheckerboardStep) ×
    (CheckerboardOpenFoldSuccessorOutput × (AddressedWord × ℕ))

attribute [local irreducible] foldedWhiteRootLayoutsProgram

set_option maxRecDepth 2750 in
/-- Install the freshly issued decoder address alongside the saved
passage and the path banks returned by the second fan. -/
def checkerboardOpenFoldStateProgram :
    Program (CheckerboardOpenFoldStateInput G k) (Option (CheckerboardReplayState G k))
      (Context_checkerboardReplayOpenFoldState G k) (optionBitEncoding State) := by
  let request := projectFirst (prodBitEncoding State Step) (prodBitEncoding Prepared_checkerboardReplayOpenFoldState Issued_checkerboardReplayOpenFoldState)
  let result := projectSecond (prodBitEncoding State Step) (prodBitEncoding Prepared_checkerboardReplayOpenFoldState Issued_checkerboardReplayOpenFoldState)
  let old := (projectFirst State Step).comp request
  let step := (projectSecond State Step).comp request
  let prepared := (projectFirst Prepared_checkerboardReplayOpenFoldState Issued_checkerboardReplayOpenFoldState).comp result
  let issued := (projectSecond Prepared_checkerboardReplayOpenFoldState Issued_checkerboardReplayOpenFoldState).comp result
  let previous := prodBitEncoding checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits Payments)
  let before := (projectSecond (prodBitEncoding N_checkerboardReplayOpenFoldState N_checkerboardReplayOpenFoldState) previous).comp old
  let static := (projectFirst (prodBitEncoding N_checkerboardReplayOpenFoldState N_checkerboardReplayOpenFoldState) previous).comp old
  let paid := (projectSecond checkerboardReplayWordsBits Payments).comp
    ((projectSecond checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits Payments)).comp before)
  let former := (projectFirst checkerboardReplayHostsBits
      (prodBitEncoding checkerboardReplayWordsBits Payments)).comp before
  let directory := (projectFirst (prodBitEncoding Roots_checkerboardReplayOpenFoldState Bound)
      (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp former
  let oldRoots := (projectFirst Roots_checkerboardReplayOpenFoldState Bound).comp directory
  let oldStore := (projectFirst Storage boundHostRosterBits).comp ((projectSecond Roots_checkerboardReplayOpenFoldState Bound).comp directory)
  let oldLayouts := (projectSecond checkerboardReplayArchivesBits Layouts).comp
    ((projectSecond (prodBitEncoding Roots_checkerboardReplayOpenFoldState Bound) (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp former)
  let host := (projectFirst Host (prodBitEncoding Bound Rows_checkerboardReplayOpenFoldState)).comp prepared
  let bound := (projectFirst Bound Rows_checkerboardReplayOpenFoldState).comp ((projectSecond Host (prodBitEncoding Bound Rows_checkerboardReplayOpenFoldState)).comp prepared)
  let live := (projectSecond Bound Rows_checkerboardReplayOpenFoldState).comp ((projectSecond Host (prodBitEncoding Bound Rows_checkerboardReplayOpenFoldState)).comp prepared)
  let final := (projectSecond Fan Fan).comp
    ((projectSecond degreeTwoWrappedArcsOutputBits (prodBitEncoding Fan Fan)).comp
        ((projectFirst ClockResult Body).comp host))
  let outer := (projectSecond Thread Path_checkerboardReplayOpenFoldState).comp final
  let optional := (projectSecond copyFanClockBits (optionBitEncoding Carry)).comp ((projectFirst Thread Path_checkerboardReplayOpenFoldState).comp
      final)
  let carry := (optionGetD Carry (([],[]),([],[]),[])).comp optional
  let paths := (projectSecond Words Registry).comp carry
  let both := ((projectFirst Path_checkerboardReplayOpenFoldState Names).comp paths).fanout outer
  let address := (projectSecond addressedWordBits N_checkerboardReplayOpenFoldState).comp issued
  let installed := foldedWhiteRootLayoutsProgram.comp
    ((step.fanout (oldRoots.fanout address)).fanout ((oldStore.fanout bound).fanout (oldLayouts.fanout both)))
  let roots := (projectFirst Roots_checkerboardReplayOpenFoldState (prodBitEncoding Bound Layouts)).comp installed
  let hostRoots := roots.fanout ((projectFirst Bound Layouts).comp
      ((projectSecond Roots_checkerboardReplayOpenFoldState (prodBitEncoding Bound Layouts)).comp installed))
  let layouts := (projectSecond Bound Layouts).comp ((projectSecond Roots_checkerboardReplayOpenFoldState (prodBitEncoding Bound Layouts)).comp
      installed)
  let saved := (projectFirst Saved foldedWhiteLoopWordsBits).comp ((projectSecond ClockResult Body).comp host)
  let banks := (projectSecond N_checkerboardReplayOpenFoldState (prodBitEncoding Raw Rows_checkerboardReplayOpenFoldState)).comp saved
  let stored := (projectSecond Raw Rows_checkerboardReplayOpenFoldState).comp banks
  let raw := (projectFirst Raw Rows_checkerboardReplayOpenFoldState).comp banks
  let hosts := hostRoots.fanout ((raw.fanout (stored.fanout live)).fanout layouts)
  let corners := (projectSecond addressedWordBits Names).comp ((projectFirst Words Registry).comp carry)
  let table := (projectFirst addressedWordBits N_checkerboardReplayOpenFoldState).comp issued
  let tapes := ((table.fanout corners).fanout paths).fanout outer
  let next := static.fanout (hosts.fanout (tapes.fanout paid))
  let present := (optionSome State).comp next
  exact (selectByBool (optionBitEncoding State)).comp
    (((optionIsSome Carry).comp optional).fanout (present.fanout
        (constant (Context_checkerboardReplayOpenFoldState G k) (optionBitEncoding State) none)))

end SymPlGH.Record
