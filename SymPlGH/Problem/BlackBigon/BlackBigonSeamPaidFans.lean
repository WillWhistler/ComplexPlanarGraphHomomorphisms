module

public import SymPlGH.Problem.BlackBigon.BlackBigonMixedFanLedger
public import SymPlGH.Problem.BlackBigon.BlackBigonSeamWithFans
public import SymPlGH.Problem.BlackBigon.BlackBigonMateStrip

/-!
# Attach the mixed payment to the actual selected black replay

The selected replay emits its own seam receipt and fan after-state.
The paired correction uses that same receipt and leaves the two
original seam aliases and the new occurrence registry available.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry Matrix

abbrev N_blackBigonSeamPaidFans := natBitEncoding
abbrev Names_blackBigonSeamPaidFans := listBitEncoding N_blackBigonSeamPaidFans
abbrev BlackBigonSeamPaidFans.Orders := listBitEncoding boolBitEncoding
open BlackBigonSeamPaidFans
abbrev BlackBigonSeamPaidFans.Tape := listBitEncoding projectedHostTokenBits
abbrev BlackBigonSeamPaidFans.Step := fieldedCheckerboardStepBits
abbrev Roots_blackBigonSeamPaidFans := prodBitEncoding rootRosterBits N_blackBigonSeamPaidFans
abbrev BlackBigonSeamPaidFans.Carry := prodBitEncoding Roots_blackBigonSeamPaidFans (prodBitEncoding Names_blackBigonSeamPaidFans (prodBitEncoding decoderStripPathsBits Orders))
abbrev Requested := prodBitEncoding blackBigonProjectedReplayInputBits Carry
abbrev SeamReceipt := blackBigonStripReceiptBits
abbrev FanAfter := optionBitEncoding blackBigonSeamFanReplayOutputBits
abbrev Replay_blackBigonSeamPaidFans := prodBitEncoding blackBigonSeamReplayOutputBits FanAfter

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Payments" => prodBitEncoding Ledger (prodBitEncoding Ledger Ledger)
local notation "Due" => prodBitEncoding (listBitEncoding physicalRootPortBits) Ledger
local notation "Output" => optionBitEncoding (prodBitEncoding Replay_blackBigonSeamPaidFans (optionBitEncoding Due))

/-- Leave the exact selected replay and its registry in the output,
with one costed correction when that replay contains a live seam. -/
def blackBigonSeamPaidFansProgram : Program (BlackBigonSeamWithFansInput × (E × (E × E)))
    (Option ((BlackBigonSeamReplayOutput × Option BlackBigonSeamFanReplayOutput) × Option (List DecoratedRootSlot × E)))
    (prodBitEncoding Requested Payments) Output := by
  let input := prodBitEncoding Requested Payments
  let source := projectFirst Requested Payments
  let replay := blackBigonSeamWithFansProgram.comp source
  let found := (optionGetD Replay_blackBigonSeamPaidFans ((.empty,none),none)).comp replay
  let output := (projectFirst blackBigonSeamReplayOutputBits FanAfter).comp found
  let whole := (projectFirst blackBigonProjectedReplayInputBits Carry).comp source
  let table := prodBitEncoding groupedWordStateBits (prodBitEncoding Names_blackBigonSeamPaidFans Names_blackBigonSeamPaidFans)
  let corner := prodBitEncoding Step Tape
  let step := (projectFirst Step Tape).comp ((projectSecond table corner).comp whole)
  let carry := (projectSecond blackBigonProjectedReplayInputBits Carry).comp source
  let roots := (projectFirst Roots_blackBigonSeamPaidFans (prodBitEncoding Names_blackBigonSeamPaidFans (prodBitEncoding decoderStripPathsBits Orders))).comp carry
  let receipts := optionBitEncoding SeamReceipt
  let receipt := (projectSecond blackBigonProjectedReplayOutputBits receipts).comp output
  let chosen := (optionGetD SeamReceipt ((false,0),[],0,0,0)).comp receipt
  let fans := (projectSecond blackBigonSeamReplayOutputBits FanAfter).comp found
  let both := ofFiniteDomain (prodBitEncoding boolBitEncoding boolBitEncoding) boolBitEncoding (fun p => p.1 && p.2)
  let paid := blackBigonSeamMixedFanLedgerProgram.comp
    (((step.fanout roots).fanout chosen).fanout (projectSecond Requested Payments))
  let enough := both.comp (((optionIsSome SeamReceipt).comp receipt).fanout
      ((optionIsSome blackBigonSeamFanReplayOutputBits).comp fans))
  let written := (selectByBool (optionBitEncoding Due)).comp
    (enough.fanout (((optionSome Due).comp paid).fanout (constant input (optionBitEncoding Due) none)))
  let fresh := (optionSome (prodBitEncoding Replay_blackBigonSeamPaidFans (optionBitEncoding Due))).comp (found.fanout written)
  exact (selectByBool Output).comp (((optionIsSome Replay_blackBigonSeamPaidFans).comp replay).fanout
      (fresh.fanout (constant input Output none)))

attribute [local irreducible] blackBigonSeamWithFansProgram blackBigonSeamMixedFanLedgerProgram

attribute [local irreducible] blackBigonSeamPaidFansProgram

namespace BlackBigonOneStripCut

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  {host : ProjectedHostTree} {mark : LiveHostProjectorMark} (cut : BlackBigonOneStripCut host mark)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

end BlackBigonOneStripCut

end SymPlGH.Record
