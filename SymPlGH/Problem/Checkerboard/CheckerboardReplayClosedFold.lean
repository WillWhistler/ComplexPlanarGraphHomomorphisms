module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayTerminalRead
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayBlackMoves
public import SymPlGH.Problem.Checkerboard.CheckerboardLastWhiteLeaf

/-!
# Close the final folded-white cut in the shared replay

The terminal flag permits the paid grouping to finish the live
root and host rosters. The resulting tape and its exact receipt
remain available to the closed-record evaluator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "State" => CheckerboardReplayState G k
local notation "StateBits" => checkerboardReplayStateBits G k
local notation "Payment" => checkerboardReplayPaymentBits G k
local notation "Payments" => listBitEncoding Payment
local notation "Movable" => prodBitEncoding checkerboardReplayWordsBits Payments

abbrev N_checkerboardReplayClosedFold := natBitEncoding
abbrev Pair_checkerboardReplayClosedFold := prodBitEncoding N_checkerboardReplayClosedFold N_checkerboardReplayClosedFold
abbrev CheckerboardReplayClosedFold.Names := listBitEncoding N_checkerboardReplayClosedFold
open CheckerboardReplayClosedFold
abbrev CheckerboardReplayClosedFold.Step := fieldedCheckerboardStepBits
abbrev CheckerboardReplayClosedFold.RootState := prodBitEncoding rootRosterBits boundHostStateBits
abbrev Raw_checkerboardReplayClosedFold := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayClosedFold := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayClosedFold.Layout := liveHostSlotDirectoryBits
abbrev CheckerboardReplayClosedFold.Hosts := checkerboardReplayHostsBits
abbrev Words_checkerboardReplayClosedFold := checkerboardReplayWordsBits
abbrev CheckerboardReplayClosedFold.Paths := decoderStripPathsBits
abbrev CheckerboardReplayClosedFold.Carry := blackBigonStackFanCarryBits
abbrev CheckerboardReplayClosedFold.CarryHead := prodBitEncoding addressedWordBits Names
abbrev CheckerboardReplayClosedFold.CarryTail := prodBitEncoding Paths Names
abbrev CheckerboardReplayClosedFold.Archives := checkerboardReplayArchivesBits
abbrev CheckerboardReplayClosedFold.Receipt := checkerboardReplayTerminalReceiptBits
abbrev CheckerboardReplayClosedFold.Terminal := prodBitEncoding addressedWordBits Receipt

namespace CheckerboardReplayState

/-- Retain the original directories, archives and completed
receipts. Both live rosters have finished. -/
def afterClosedFold (state : State) (output : AddressedWord × CheckerboardReplayTerminalReceipt) : State :=
  let hosts : CheckerboardReplayHosts :=
    (([],(state.boundHosts.1,[])),((state.rawArchive,state.projectedArchive,[]),state.layouts))
  let words : CheckerboardReplayWords := (((output.1,state.corners),state.carry.2),state.outer)
  (state.1,hosts,words,state.payments ++ [CheckerboardReplayPayment.closedFold output.2])

end CheckerboardReplayState

set_option maxRecDepth 2600 in
def writeClosedFold :
    Program ((AddressedWord × CheckerboardReplayTerminalReceipt) × State) State
      (prodBitEncoding Terminal StateBits) StateBits := by
  let input := prodBitEncoding Terminal StateBits
  let reply := projectFirst Terminal StateBits
  let old := projectSecond Terminal StateBits
  let values := (projectSecond Pair_checkerboardReplayClosedFold (prodBitEncoding Hosts Movable)).comp old
  let hosts := (projectFirst Hosts Movable).comp values
  let bound := (projectSecond rootRosterBits boundHostStateBits).comp
    ((projectFirst RootState (prodBitEncoding Archives Layout)).comp hosts)
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp bound
  let rootState := (constant input rootRosterBits []).fanout (storage.fanout (constant input boundHostRosterBits []))
  let banks := (projectSecond RootState (prodBitEncoding Archives Layout)).comp hosts
  let archive := (projectFirst Archives Layout).comp banks
  let raw := (projectFirst Raw_checkerboardReplayClosedFold (prodBitEncoding Rows_checkerboardReplayClosedFold Rows_checkerboardReplayClosedFold)).comp archive
  let saved := (projectFirst Rows_checkerboardReplayClosedFold Rows_checkerboardReplayClosedFold).comp ((projectSecond Raw_checkerboardReplayClosedFold (prodBitEncoding Rows_checkerboardReplayClosedFold Rows_checkerboardReplayClosedFold)).comp archive)
  let layouts := (projectSecond Archives Layout).comp banks
  let retired := rootState.fanout ((raw.fanout (saved.fanout (constant input Rows_checkerboardReplayClosedFold []))).fanout layouts)
  let original := (projectSecond Hosts Movable).comp values
  let words := (projectFirst Words_checkerboardReplayClosedFold Payments).comp original
  let carry := (projectFirst Carry Paths).comp words
  let outer := (projectSecond Carry Paths).comp words
  let corners := (projectSecond addressedWordBits Names).comp ((projectFirst CarryHead CarryTail).comp carry)
  let paths := (projectSecond CarryHead CarryTail).comp carry
  let terminalWord := (projectFirst addressedWordBits Receipt).comp reply
  let terminalReceipt := (projectSecond addressedWordBits Receipt).comp reply
  let pay := (checkerboardReplayClosedFoldPaymentProgram (G := G) (k := k)).comp terminalReceipt
  let ledger := (appendFramedList Payment).comp (((projectSecond Words_checkerboardReplayClosedFold Payments).comp original).fanout
    ((singletonFramedList Payment).comp pay))
  let traffic := ((terminalWord.fanout corners).fanout paths).fanout outer
  let fixed := (projectFirst Pair_checkerboardReplayClosedFold (prodBitEncoding Hosts Movable)).comp old
  exact fixed.fanout (retired.fanout (traffic.fanout ledger))

set_option maxRecDepth 2900 in
private theorem writeClosedFold_run (output : AddressedWord × CheckerboardReplayTerminalReceipt) (state : State) :
    (writeClosedFold (G := G) (k := k)).run (output,state) = state.afterClosedFold output := by
  simp only [writeClosedFold,CheckerboardReplayState.afterClosedFold,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,constant_run,checkerboardReplayClosedFoldPaymentProgram_run,
    appendFramedList_run,singletonFramedList_run]

/-- The printed terminal flag controls the closed folded-white path. -/
def checkerboardReplayClosedFoldProgram : CheckerboardReplayCutProgram G k := by
  let input := prodBitEncoding StateBits Step
  let result := optionBitEncoding StateBits
  let old := projectFirst StateBits Step
  let step := projectSecond StateBits Step
  let closed := (writeClosedFold (G := G) (k := k)).comp
    (checkerboardReplayClosedFoldReadProgram.fanout old)
  let live := (optionSome StateBits).comp closed
  let empty := constant input result none
  exact (selectByBool result).comp ((foldedWhiteTerminalBitProgram.comp step).fanout (live.fanout empty))

attribute [local irreducible] checkerboardReplayClosedFoldReadProgram foldedWhiteStepSlotsProgram

set_option maxRecDepth 2700 in
/-- The closed fold replay updates the state when the terminal slot flag is set, and fails
    otherwise. -/
theorem checkerboardReplayClosedFoldProgram_run (state : State) (step : FieldedCheckerboardStep) :
    (checkerboardReplayClosedFoldProgram (G := G) (k := k)).run (state,step) =
      if (foldedWhiteStepSlotsProgram.run step).2.2.2 then
        some (state.afterClosedFold (checkerboardReplayClosedFoldReadProgram.run (state,step)))
      else none := by
  simp only [checkerboardReplayClosedFoldProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run, constant_run, selectByBool_run, optionSome_run, writeClosedFold_run,
        foldedWhiteTerminalBitProgram_run]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_checkerboardReplayClosedFold := FieldedNonzeroConnectedInput D.residuePalette
abbrev CheckerboardReplayClosedFold.source (x : Input_checkerboardReplayClosedFold D) := publicBlockFaceMap x.val.val.val.val.graph
abbrev CheckerboardReplayClosedFold.trace (x : Input_checkerboardReplayClosedFold D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

set_option maxRecDepth 2450 in
/-- The actual last printed row selects the paid closed group and
stores its exact receipt in the shared replay. -/
theorem framedCheckerboardReplayClosedFold_atLastClock (x : Input_checkerboardReplayClosedFold D)
    (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (state : State) :
    let step := (trace D x).get ⟨clock,active⟩
    (checkerboardReplayClosedFoldProgram (G := G) (k := k)).run (state,step) =
      some (state.afterClosedFold (checkerboardReplayClosedFoldReadProgram.run (state,step))) := by
  intro step
  obtain ⟨_,_,terminal,_⟩ := fieldedEvenCheckerboardTraceProgram_terminalHostSlots D.residuePalette x.val.val
    x.val.property.1 clock active C last
  rw [checkerboardReplayClosedFoldProgram_run,terminal]
  rfl

end SymPlGH.Record
