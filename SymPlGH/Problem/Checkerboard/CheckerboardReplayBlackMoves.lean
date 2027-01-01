module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.Fielded.FieldedCheckerboardReplayProgram

/-!
# Run the two measured black moves in the common replay state

Both moves update the numbered roots, live hosts and word banks
on the original selected row. The writer keeps each measured
payment and the retiring tip's persistent address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E
local notation "State" => CheckerboardReplayState G k
local notation "Payment" => checkerboardReplayPaymentBits G k
local notation "Payments" => listBitEncoding Payment
local notation "StateBits" => checkerboardReplayStateBits G k
local notation "Movable" => prodBitEncoding checkerboardReplayWordsBits Payments

abbrev N_checkerboardReplayBlackMoves := natBitEncoding
abbrev Names_checkerboardReplayBlackMoves := listBitEncoding N_checkerboardReplayBlackMoves
abbrev Pair_checkerboardReplayBlackMoves := prodBitEncoding N_checkerboardReplayBlackMoves N_checkerboardReplayBlackMoves
abbrev CheckerboardReplayBlackMoves.Step := fieldedCheckerboardStepBits
open CheckerboardReplayBlackMoves
abbrev CheckerboardReplayBlackMoves.RootState := prodBitEncoding rootRosterBits boundHostStateBits
abbrev Raw_checkerboardReplayBlackMoves := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayBlackMoves := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayBlackMoves.Projected := prodBitEncoding Rows_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves
abbrev CheckerboardReplayBlackMoves.Layout := liveHostSlotDirectoryBits
abbrev CheckerboardReplayBlackMoves.Hosts := checkerboardReplayHostsBits
abbrev Words_checkerboardReplayBlackMoves := checkerboardReplayWordsBits
abbrev CheckerboardReplayBlackMoves.Paths := decoderStripPathsBits
abbrev PathPair := prodBitEncoding Paths Paths
abbrev CheckerboardReplayBlackMoves.Carry := blackBigonStackFanCarryBits
abbrev CheckerboardReplayBlackMoves.CarryHead := prodBitEncoding addressedWordBits Names_checkerboardReplayBlackMoves
abbrev CheckerboardReplayBlackMoves.CarryTail := prodBitEncoding Paths Names_checkerboardReplayBlackMoves
abbrev CheckerboardReplayBlackMoves.Archives := checkerboardReplayArchivesBits
abbrev CheckerboardReplayBlackMoves.Graft := blackLeafFrozenGraftOutputBits
abbrev CheckerboardReplayBlackMoves.Frozen := blackLeafResolvedFreezeOutputBits
abbrev CheckerboardReplayBlackMoves.Tip := blackLeafStackRuntimeOutputBits
abbrev CheckerboardReplayBlackMoves.Live := prodBitEncoding boundHostStateBits Rows_checkerboardReplayBlackMoves
abbrev FrozenBank := prodBitEncoding Raw_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves
abbrev FrozenSelection := prodBitEncoding N_checkerboardReplayBlackMoves Live
abbrev CheckerboardReplayBlackMoves.Grafted := prodBitEncoding rootRosterBits Frozen

local notation "BigonPrices" => blackBigonStackFanLedgersBits G k
local notation "LeafPrices" => listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k))
local notation "BigonPay" => blackBigonPaidClockOutputBits G k
local notation "LeafPay" => blackLeafBaseFanLedgerOutputBits G k
local notation "StepInput" => prodBitEncoding StateBits Step

def acceptReply {Reply Context Result : Type} {reply : BitEncoding Reply}
    {context : BitEncoding Context} {result : BitEncoding Result} (fallback : Reply)
    (write : Program (Reply × Context) (Option Result)
      (prodBitEncoding reply context) (optionBitEncoding result)) :
    Program (Option Reply × Context) (Option Result)
      (prodBitEncoding (optionBitEncoding reply) context) (optionBitEncoding result) :=
  let pair := prodBitEncoding reply (optionBitEncoding result)
  (projectSecond reply (optionBitEncoding result)).comp
    ((optionGetD pair (fallback,none)).comp (mapOptionWithRetained write fallback))

namespace CheckerboardReplayState

end CheckerboardReplayState

/-- The program preparing the input of the black bigon move. -/
def replayBigonInput : Program (State × FieldedCheckerboardStep) BlackBigonMeasuredClockInput
    StepInput blackBigonMeasuredClockInputBits := by
  let state := projectFirst StateBits Step
  let step := projectSecond StateBits Step
  let constants := (projectFirst Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp state
  let remainder := (projectSecond Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp state
  let hosts := (projectFirst Hosts Movable).comp remainder
  let root := (projectFirst RootState (prodBitEncoding Archives Layout)).comp hosts
  let body := (projectSecond RootState (prodBitEncoding Archives Layout)).comp hosts
  let projected := (projectSecond Raw_checkerboardReplayBlackMoves Projected).comp ((projectFirst Archives Layout).comp body)
  let bySlot := (projectSecond Archives Layout).comp body
  let table := (projectFirst Words_checkerboardReplayBlackMoves Payments).comp ((projectSecond Hosts Movable).comp remainder)
  let carry := (projectFirst Carry Paths).comp table
  let outer := (projectSecond Carry Paths).comp table
  let word := (projectFirst addressedWordBits Names_checkerboardReplayBlackMoves).comp ((projectFirst CarryHead CarryTail).comp carry)
  let corners := (projectSecond addressedWordBits Names_checkerboardReplayBlackMoves).comp ((projectFirst CarryHead CarryTail).comp carry)
  let ending := (projectSecond N_checkerboardReplayBlackMoves N_checkerboardReplayBlackMoves).comp constants
  let saved := (projectSecond CarryHead CarryTail).comp carry
  let inner := (projectFirst Paths Names_checkerboardReplayBlackMoves).comp saved
  let registry := (projectSecond Paths Names_checkerboardReplayBlackMoves).comp saved
  exact (((word.fanout ending).fanout registry).fanout (step.fanout root)).fanout
    (projected.fanout (bySlot.fanout (inner.fanout outer))) |>.fanout corners

/-- The program preparing the input of the black leaf move. -/
def replayLeafInput : Program (State × FieldedCheckerboardStep) BlackLeafMeasuredBaseFanInput
    StepInput blackLeafMeasuredBaseFanInputBits := by
  let state := projectFirst StateBits Step
  let step := projectSecond StateBits Step
  let constants := (projectFirst Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp state
  let body := (projectSecond Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp state
  let hosts := (projectFirst Hosts Movable).comp body
  let rootState := (projectFirst RootState (prodBitEncoding Archives Layout)).comp hosts
  let root := (projectFirst rootRosterBits boundHostStateBits).comp rootState
  let bound := (projectSecond rootRosterBits boundHostStateBits).comp rootState
  let bindings := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp
    ((projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp bound)
  let banks := (projectFirst Archives Layout).comp ((projectSecond RootState (prodBitEncoding Archives Layout)).comp
      hosts)
  let raw := (projectFirst Raw_checkerboardReplayBlackMoves Projected).comp banks
  let projected := (projectSecond Raw_checkerboardReplayBlackMoves Projected).comp banks
  let table := (projectFirst Words_checkerboardReplayBlackMoves Payments).comp ((projectSecond Hosts Movable).comp body)
  let carry := (projectFirst Carry Paths).comp table
  let outer := (projectSecond Carry Paths).comp table
  let word := (projectFirst addressedWordBits Names_checkerboardReplayBlackMoves).comp ((projectFirst CarryHead CarryTail).comp carry)
  let corners := (projectSecond addressedWordBits Names_checkerboardReplayBlackMoves).comp ((projectFirst CarryHead CarryTail).comp carry)
  let ending := (projectSecond N_checkerboardReplayBlackMoves N_checkerboardReplayBlackMoves).comp constants
  let negative := (projectFirst N_checkerboardReplayBlackMoves N_checkerboardReplayBlackMoves).comp constants
  let saved := (projectSecond CarryHead CarryTail).comp carry
  let inner := (projectFirst Paths Names_checkerboardReplayBlackMoves).comp saved
  let registry := (projectSecond Paths Names_checkerboardReplayBlackMoves).comp saved
  let context := negative.fanout ((root.fanout bindings).fanout (inner.fanout outer))
  let request := (step.fanout (bound.fanout projected)).fanout (raw.fanout context)
  exact (request.fanout ((word.fanout ending).fanout registry)).fanout corners

abbrev BigonWritten := blackBigonStackFanRootOutputBits
abbrev BigonCore := prodBitEncoding addressedWordBits RootState
abbrev BigonRetained := prodBitEncoding blackBigonMixedSuccessorBits (prodBitEncoding N_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves)
abbrev BigonOutputWords := prodBitEncoding Names_checkerboardReplayBlackMoves (prodBitEncoding Names_checkerboardReplayBlackMoves PathPair)
abbrev LeafWritten := blackLeafFrozenBaseFanOutputBits
abbrev LeafFan := prodBitEncoding unaryNatBitEncoding blackBigonStackFanOuterStateBits

def writeBigonState :
    Program (BlackBigonStackFanRootOutput × (BlackBigonStackFanLedgers G k × State)) State
      (prodBitEncoding BigonWritten (prodBitEncoding BigonPrices StateBits)) StateBits := by
  let previous := projectSecond BigonWritten (prodBitEncoding BigonPrices StateBits)
  let old := (projectSecond BigonPrices StateBits).comp previous
  let prices := (projectFirst BigonPrices StateBits).comp previous
  let written := projectFirst BigonWritten (prodBitEncoding BigonPrices StateBits)
  let graft := (projectFirst BigonRetained BigonOutputWords).comp written
  let carry := (projectSecond BigonRetained BigonOutputWords).comp written
  let next := (projectFirst blackBigonMixedSuccessorBits (prodBitEncoding N_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves)).comp graft
  let retained := (projectSecond BigonCore Layout).comp next
  let data := (projectFirst BigonCore Layout).comp next
  let root := (projectSecond addressedWordBits RootState).comp data
  let live := (projectSecond N_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves).comp ((projectSecond blackBigonMixedSuccessorBits (prodBitEncoding N_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves)).comp
      graft)
  let oldData := (projectSecond Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp old
  let banks := (projectFirst Archives Layout).comp
    ((projectSecond RootState (prodBitEncoding Archives Layout)).comp ((projectFirst Hosts Movable).comp oldData))
  let raw := (projectFirst Raw_checkerboardReplayBlackMoves Projected).comp banks
  let saved := (projectFirst Rows_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves).comp ((projectSecond Raw_checkerboardReplayBlackMoves Projected).comp banks)
  let hosts := root.fanout ((raw.fanout (saved.fanout live)).fanout retained)
  let table := (projectFirst addressedWordBits RootState).comp data
  let corners := (projectFirst Names_checkerboardReplayBlackMoves (prodBitEncoding Names_checkerboardReplayBlackMoves PathPair)).comp carry
  let transport := (projectSecond Names_checkerboardReplayBlackMoves (prodBitEncoding Names_checkerboardReplayBlackMoves PathPair)).comp carry
  let registry := (projectFirst Names_checkerboardReplayBlackMoves PathPair).comp transport
  let paths := (projectSecond Names_checkerboardReplayBlackMoves PathPair).comp transport
  let inner := (projectFirst Paths Paths).comp paths
  let outer := (projectSecond Paths Paths).comp paths
  let words := (((table.fanout corners).fanout (inner.fanout registry))).fanout outer
  let receipt := checkerboardReplayBlackBigonPaymentProgram.comp prices
  let payments := (projectSecond Words_checkerboardReplayBlackMoves Payments).comp ((projectSecond Hosts Movable).comp oldData)
  let receipts := (appendFramedList Payment).comp (payments.fanout ((singletonFramedList Payment).comp receipt))
  exact ((projectFirst Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp old).fanout (hosts.fanout (words.fanout receipts))

def writeLeafState :
    Program (BlackBigonStackFanCarry × (BlackLeafBaseFanLedgerOutput G k × State)) State
      (prodBitEncoding Carry (prodBitEncoding LeafPay StateBits)) StateBits := by
  let carry := projectFirst Carry (prodBitEncoding LeafPay StateBits)
  let previous := projectSecond Carry (prodBitEncoding LeafPay StateBits)
  let old := (projectSecond LeafPay StateBits).comp previous
  let paid := (projectFirst LeafPay StateBits).comp previous
  let written := (projectFirst LeafWritten LeafPrices).comp paid
  let prices := (projectSecond LeafWritten LeafPrices).comp paid
  let graft := (projectFirst Graft LeafFan).comp written
  let frozen := (projectSecond rootRosterBits Frozen).comp ((projectSecond Tip Grafted).comp graft)
  let roots := (projectFirst rootRosterBits Frozen).comp ((projectSecond Tip Grafted).comp graft)
  let selected := (projectSecond N_checkerboardReplayBlackMoves Live).comp ((projectFirst FrozenSelection FrozenBank).comp frozen)
  let state := (projectFirst boundHostStateBits Rows_checkerboardReplayBlackMoves).comp selected
  let live := (projectSecond boundHostStateBits Rows_checkerboardReplayBlackMoves).comp selected
  let banks := (projectSecond FrozenSelection FrozenBank).comp frozen
  let raw := (projectFirst Raw_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves).comp banks
  let saved := (projectSecond Raw_checkerboardReplayBlackMoves Rows_checkerboardReplayBlackMoves).comp banks
  let oldData := (projectSecond Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp old
  let layouts := (projectSecond Archives Layout).comp
    ((projectSecond RootState (prodBitEncoding Archives Layout)).comp ((projectFirst Hosts Movable).comp oldData))
  let hosts := (roots.fanout state).fanout ((raw.fanout (saved.fanout live)).fanout layouts)
  let outer := (projectSecond blackBigonStackFanThreadBits Paths).comp
    ((projectSecond unaryNatBitEncoding blackBigonStackFanOuterStateBits).comp
        ((projectSecond Graft LeafFan).comp written))
  let words := carry.fanout outer
  let tip := (projectSecond blackBigonStackRetainedOutputBits blackLeafNumberedTipBits).comp
    ((projectFirst Tip Grafted).comp graft)
  let original := (projectFirst N_checkerboardReplayBlackMoves groupedWordStateBits).comp tip
  let handle := (projectSecond addressedWordBits N_checkerboardReplayBlackMoves).comp ((projectSecond N_checkerboardReplayBlackMoves groupedWordStateBits).comp tip)
  let receipt := checkerboardReplayBlackLeafPaymentProgram.comp ((original.fanout handle).fanout prices)
  let payments := (projectSecond Words_checkerboardReplayBlackMoves Payments).comp ((projectSecond Hosts Movable).comp oldData)
  let receipts := (appendFramedList Payment).comp (payments.fanout ((singletonFramedList Payment).comp receipt))
  exact ((projectFirst Pair_checkerboardReplayBlackMoves (prodBitEncoding Hosts Movable)).comp old).fanout (hosts.fanout (words.fanout receipts))

abbrev BigonReceipt := prodBitEncoding blackBigonStackReplayOutputBits (optionBitEncoding BigonWritten)
abbrev BigonReply := prodBitEncoding BigonPay StateBits
abbrev LeafReply := prodBitEncoding LeafPay StateBits

/-- The program accepting the reply of the black bigon move. -/
def acceptBigonReply : Program (BlackBigonPaidClockOutput G k × State) (Option State)
    BigonReply (optionBitEncoding StateBits) := by
  let paid := projectFirst BigonPay StateBits
  let outcome := (projectSecond blackBigonStackReplayOutputBits (optionBitEncoding BigonWritten)).comp
    ((projectFirst BigonReceipt BigonPrices).comp paid)
  let state := projectSecond BigonPay StateBits
  let prices := (projectSecond BigonReceipt BigonPrices).comp paid
  let write := (optionSome StateBits).comp (writeBigonState (G := G) (k := k))
  exact (acceptReply default write).comp (outcome.fanout (prices.fanout state))

def acceptLeafReply : Program (BlackLeafBaseFanLedgerOutput G k × State) (Option State)
    LeafReply (optionBitEncoding StateBits) := by
  let paid := projectFirst LeafPay StateBits
  let outcome := (projectFirst LeafWritten LeafPrices).comp paid
  let fan := (projectSecond unaryNatBitEncoding blackBigonStackFanOuterStateBits).comp
    ((projectSecond Graft LeafFan).comp outcome)
  let thread := (projectFirst blackBigonStackFanThreadBits Paths).comp fan
  let clock := prodBitEncoding Step (prodBitEncoding rootRosterBits N_checkerboardReplayBlackMoves)
  let carry := (projectSecond clock (optionBitEncoding Carry)).comp thread
  let write := (optionSome StateBits).comp (writeLeafState (G := G) (k := k))
  exact (acceptReply default write).comp (carry.fanout (Program.identity LeafReply))

/-- Run the original measured tag-one replay once. A failed
retirement or incomplete fan leaves no next state. -/
def checkerboardReplayBlackBigonProgram (left right : E) (menu : List Factors) (turn : E →* E) :
    Program (State × FieldedCheckerboardStep) (Option State) StepInput (optionBitEncoding StateBits) :=
  (acceptReply default (acceptBigonReply (G := G) (k := k))).comp
    (((blackBigonPaidClockProgram left right menu turn).comp replayBigonInput).fanout (projectFirst StateBits Step))

/-- Run the tag-two paid replay once and retain the retiring word
handle beside the new host and path banks. -/
def checkerboardReplayBlackLeafProgram (left right : E) (menu : List Factors) (turn : E →* E) :
    Program (State × FieldedCheckerboardStep) (Option State) StepInput (optionBitEncoding StateBits) :=
  (acceptReply default (acceptLeafReply (G := G) (k := k))).comp
    (((blackLeafMeasuredBaseFanLedgerProgram left right menu turn).comp replayLeafInput).fanout
        (projectFirst StateBits Step))

attribute [local irreducible] blackBigonPaidClockProgram blackLeafMeasuredBaseFanLedgerProgram

/-- All five branches consume the same encoded entering state. -/
abbrev CheckerboardReplayCutProgram (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  Program (CheckerboardReplayState G k × FieldedCheckerboardStep) (Option (CheckerboardReplayState G k))
    (prodBitEncoding (checkerboardReplayStateBits G k) Step) (optionBitEncoding (checkerboardReplayStateBits G k))

local notation "Move" => CheckerboardReplayCutProgram G k

/-- Select a move without changing the state representation used by the fold. -/
def checkerboardReplayBranch (left right : E) (menu : List Factors) (turn : E →* E)
    (degreeTwo whiteBigon foldedWhite : Move) : Fin 5 → Move
  | ⟨0,_⟩ => degreeTwo
  | ⟨1,_⟩ => checkerboardReplayBlackBigonProgram left right menu turn
  | ⟨2,_⟩ => checkerboardReplayBlackLeafProgram left right menu turn
  | ⟨3,_⟩ => whiteBigon
  | ⟨4,_⟩ => foldedWhite

/-- An earlier failed reply carries `none` through each later cut. -/
def liftCheckerboardReplayCutProgram (advance : Move) :
    Program (Option State × FieldedCheckerboardStep) (Option State)
      (prodBitEncoding (optionBitEncoding StateBits) Step) (optionBitEncoding StateBits) :=
  acceptReply default advance

/-- Feed the concrete state to the five-way chronological
dispatcher. An absent state remains absent and cannot issue a later move. -/
def checkerboardReplayMoveProgram (left right : E) (menu : List Factors) (turn : E →* E)
    (degreeTwo whiteBigon foldedWhite : Move) :
    Program (Option State × FieldedCheckerboardStep) (Option State)
      (prodBitEncoding (optionBitEncoding StateBits) Step) (optionBitEncoding StateBits) :=
  fieldedCheckerboardMoveProgram (optionBitEncoding StateBits)
    (fun tag => liftCheckerboardReplayCutProgram
      (checkerboardReplayBranch left right menu turn degreeTwo whiteBigon foldedWhite tag)) none

attribute [local irreducible] checkerboardReplayBlackBigonProgram checkerboardReplayBlackLeafProgram

end SymPlGH.Record
