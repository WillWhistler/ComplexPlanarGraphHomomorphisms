module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayDegreeTwoInput
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayBlackMoves
public import SymPlGH.Problem.Degree.DegreeTwoPricedRootReplay
public import SymPlGH.Problem.Live.LiveHostLayoutFit

/-!
# Execute M2 in the shared checkerboard replay state

The exact priced move supplies the successor roots, all archive
rows and both path banks. The new passage receives its real layout
key and the live layouts read the updated COPY contours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E
local notation "State" => checkerboardReplayStateBits G k
local notation "Payment" => checkerboardReplayPaymentBits G k
local notation "Payments" => listBitEncoding (checkerboardReplayPaymentBits G k)
local notation "Prices" => blackBigonStackFanLedgersBits G k

abbrev N_checkerboardReplayDegreeTwo := natBitEncoding
abbrev CheckerboardReplayDegreeTwo.Step := fieldedCheckerboardStepBits
open CheckerboardReplayDegreeTwo
abbrev Roots_checkerboardReplayDegreeTwo := rootRosterBits
abbrev CheckerboardReplayDegreeTwo.Bound := boundHostStateBits
abbrev CheckerboardReplayDegreeTwo.Storage := hostOccurrenceStorageBits
abbrev CheckerboardReplayDegreeTwo.Paths := decoderStripPathsBits
abbrev CheckerboardReplayDegreeTwo.Registry := prodBitEncoding Paths (listBitEncoding N_checkerboardReplayDegreeTwo)
abbrev CheckerboardReplayDegreeTwo.Paid := degreeTwoPaidWrappedReplayOutputBits
abbrev CheckerboardReplayDegreeTwo.Saved := prodBitEncoding (prodBitEncoding addressedWordBits N_checkerboardReplayDegreeTwo) Registry
abbrev CheckerboardReplayDegreeTwo.Final := prodBitEncoding Roots_checkerboardReplayDegreeTwo checkerboardReplayWordsBits
abbrev CheckerboardReplayDegreeTwo.Replay := prodBitEncoding Paid Final
abbrev Raw_checkerboardReplayDegreeTwo := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayDegreeTwo := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayDegreeTwo.Banks := prodBitEncoding Raw_checkerboardReplayDegreeTwo Rows_checkerboardReplayDegreeTwo
abbrev CheckerboardReplayDegreeTwo.Write := prodBitEncoding (prodBitEncoding N_checkerboardReplayDegreeTwo Banks) Rows_checkerboardReplayDegreeTwo
abbrev CheckerboardReplayDegreeTwo.Layouts := liveHostSlotDirectoryBits
abbrev CornerPaths := prodBitEncoding (listBitEncoding N_checkerboardReplayDegreeTwo) Paths
local notation "Reply" => prodBitEncoding Replay Prices
local notation "Input" => prodBitEncoding Reply State

set_option maxRecDepth 2550 in
def updateCheckerboardDegreeTwoProgram :
    Program ((DegreeTwoPaidRootReplayOutput × BlackBigonStackFanLedgers G k) × CheckerboardReplayState G k)
      _ Input State := by
  let reply := projectFirst Reply State
  let replay := (projectFirst Replay Prices).comp reply
  let price := (projectSecond Replay Prices).comp reply
  let old := projectSecond Reply State
  let fixed := prodBitEncoding N_checkerboardReplayDegreeTwo N_checkerboardReplayDegreeTwo
  let entry := prodBitEncoding checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits Payments)
  let static := (projectFirst fixed entry).comp old
  let entered := (projectSecond fixed entry).comp old
  let before := (projectFirst checkerboardReplayHostsBits
      (prodBitEncoding checkerboardReplayWordsBits Payments)).comp entered
  let oldGraph := (projectFirst (prodBitEncoding Roots_checkerboardReplayDegreeTwo Bound)
      (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp before
  let oldStorage := (projectFirst Storage boundHostRosterBits).comp ((projectSecond Roots_checkerboardReplayDegreeTwo Bound).comp oldGraph)
  let oldLayouts := (projectSecond checkerboardReplayArchivesBits Layouts).comp
    ((projectSecond (prodBitEncoding Roots_checkerboardReplayDegreeTwo Bound) (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp before)
  let history := (projectSecond checkerboardReplayWordsBits Payments).comp
    ((projectSecond checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits Payments)).comp entered)
  let successor := (projectSecond Paid Final).comp replay
  let roots := (projectFirst Roots_checkerboardReplayDegreeTwo checkerboardReplayWordsBits).comp successor
  let words := (projectSecond Roots_checkerboardReplayDegreeTwo checkerboardReplayWordsBits).comp successor
  let decoder := (projectFirst Paths (listBitEncoding N_checkerboardReplayDegreeTwo)).comp
    ((projectSecond (prodBitEncoding addressedWordBits (listBitEncoding N_checkerboardReplayDegreeTwo)) Registry).comp
      ((projectFirst blackBigonStackFanCarryBits Paths).comp words))
  let outer := (projectSecond blackBigonStackFanCarryBits Paths).comp words
  let mounted := (projectFirst degreeTwoWrappedReplayOutputBits CornerPaths).comp ((projectFirst Paid Final).comp
      replay)
  let row := (projectSecond degreeTwoWrappedArcsOutputBits
      (prodBitEncoding Write (prodBitEncoding Bound Saved))).comp mounted
  let printed := (projectFirst Write (prodBitEncoding Bound Saved)).comp row
  let bound := (projectFirst Bound Saved).comp ((projectSecond Write (prodBitEncoding Bound Saved)).comp row)
  let newStorage := (projectFirst Storage boundHostRosterBits).comp bound
  let fringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp newStorage
  let archive := (projectSecond N_checkerboardReplayDegreeTwo Banks).comp ((projectFirst (prodBitEncoding N_checkerboardReplayDegreeTwo Banks) Rows_checkerboardReplayDegreeTwo).comp printed)
  let live := (projectSecond (prodBitEncoding N_checkerboardReplayDegreeTwo Banks) Rows_checkerboardReplayDegreeTwo).comp printed
  let bank := ((projectFirst Raw_checkerboardReplayDegreeTwo Rows_checkerboardReplayDegreeTwo).comp archive).fanout (((projectSecond Raw_checkerboardReplayDegreeTwo Rows_checkerboardReplayDegreeTwo).comp archive).fanout live)
  let added := liveHostSlotDirectoryExtendStorageProgram.comp (oldLayouts.fanout (oldStorage.fanout newStorage))
  let slots := (flattenFramedList boundHostSlotBits).comp ((projectSecond Storage boundHostRosterBits).comp bound)
  let layouts := liveCornerLayoutRefreshProgram.comp (((roots.fanout fringe).fanout (decoder.fanout outer)).fanout
    (slots.fanout added))
  let tag := checkerboardReplayDegreeTwoPaymentProgram.comp price
  let receipts := appendFramedList Payment |>.comp
    (history.fanout ((singletonFramedList Payment).comp tag))
  exact static.fanout (((roots.fanout bound).fanout (bank.fanout layouts)).fanout (words.fanout receipts))

attribute [local irreducible] liveHostSlotDirectoryExtendStorageProgram liveCornerLayoutRefreshProgram

/-- The current state provides the entering COPY roster and both price
lists accompany exactly the returned live state. -/
def checkerboardDegreeTwoReplayProgram (turn : E →* E) (left right : E) (menu : List Factors) :
    Program (CheckerboardReplayState G k × FieldedCheckerboardStep) (Option (CheckerboardReplayState G k))
      (prodBitEncoding State Step) (optionBitEncoding State) :=
  let result := (degreeTwoPricedRootReplayProgram turn left right menu).comp checkerboardDegreeTwoInputProgram
  let next := (mapOptionWithRetained updateCheckerboardDegreeTwoProgram default).comp (result.fanout
      (projectFirst State Step))
  (mapOptionProgram (projectSecond Reply State) default).comp next

attribute [local irreducible] degreeTwoPricedRootReplayProgram checkerboardDegreeTwoInputProgram
    updateCheckerboardDegreeTwoProgram

end SymPlGH.Record
