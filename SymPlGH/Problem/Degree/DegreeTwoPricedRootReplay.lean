module

public import SymPlGH.Problem.Degree.DegreeTwoSavedCornerReplay
public import SymPlGH.Problem.Degree.DegreeTwoEndpointPaidFan
public import SymPlGH.Problem.Native.NativePassageLedgerProgram

/-!
# Retain the two exact field price lists in the M2 successor

Both lists use the visit receipt emitted by the same replay as the
final root and paths. The prices read the entering word table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
local notation "E" => ScalarLedger G k
local notation "Factors" => NativePassageFactors E

abbrev N_degreeTwoPricedRootReplay := natBitEncoding
abbrev DegreeTwoPricedRootReplay.Step := fieldedCheckerboardStepBits
open DegreeTwoPricedRootReplay
abbrev Roots_degreeTwoPricedRootReplay := rootRosterBits
abbrev Path_degreeTwoPricedRootReplay := decoderStripPathsBits
abbrev DegreeTwoPricedRootReplay.Outer := prodBitEncoding (listBitEncoding N_degreeTwoPricedRootReplay) Path_degreeTwoPricedRootReplay
abbrev DegreeTwoPricedRootReplay.Before := degreeTwoPaidWrappedReplayInputBits
abbrev DegreeTwoPricedRootReplay.Paid := degreeTwoPaidWrappedReplayOutputBits
abbrev After := prodBitEncoding Roots_degreeTwoPricedRootReplay (prodBitEncoding blackBigonStackFanCarryBits Path_degreeTwoPricedRootReplay)
abbrev DegreeTwoPricedRootReplay.Replay := prodBitEncoding Paid After
abbrev Input_degreeTwoPricedRootReplay := prodBitEncoding Replay Before
/-- The bit encoding of a price. -/
abbrev degreeTwoPricedRootReplayPrice (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  listBitEncoding (optionBitEncoding (blackBigonStackPaidFanBits G k))

local notation "Prices" => prodBitEncoding (degreeTwoPricedRootReplayPrice G k) (degreeTwoPricedRootReplayPrice G k)

set_option maxRecDepth 2550 in
def degreeTwoRootPricesProgram (turn : E →* E) (left right : E) (menu : List Factors) :
    Program (DegreeTwoPaidRootReplayOutput × DegreeTwoPaidWrappedReplayInput) _ Input_degreeTwoPricedRootReplay Prices := by
  let out := projectFirst Replay Before
  let old := (projectFirst degreeTwoAddressedCyclicReplayInputBits Outer).comp (projectSecond Replay Before)
  let host := (projectFirst degreeTwoWrappedReplayOutputBits Outer).comp ((projectFirst Paid After).comp out)
  let archive := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
  let rows := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
  let save := prodBitEncoding (prodBitEncoding Step (prodBitEncoding rows rows)) (prodBitEncoding archive
      archivedHostLocalSlotBits)
  let request := prodBitEncoding save (listBitEncoding unitBitEncoding)
  let words := prodBitEncoding addressedWordBits savedHostWordRosterBits
  let data := prodBitEncoding boundHostStateBits (prodBitEncoding words (prodBitEncoding Roots_degreeTwoPricedRootReplay Path_degreeTwoPricedRootReplay))
  let time := (projectFirst Step (prodBitEncoding rows rows)).comp
    ((projectFirst (prodBitEncoding Step (prodBitEncoding rows rows))
        (prodBitEncoding archive archivedHostLocalSlotBits)).comp
      ((projectFirst save (listBitEncoding unitBitEncoding)).comp ((projectFirst request data).comp old)))
  let placed := (projectSecond words (prodBitEncoding Roots_degreeTwoPricedRootReplay Path_degreeTwoPricedRootReplay)).comp
    ((projectSecond boundHostStateBits (prodBitEncoding words (prodBitEncoding Roots_degreeTwoPricedRootReplay Path_degreeTwoPricedRootReplay))).comp
      ((projectSecond request data).comp old))
  let roots := (projectFirst Roots_degreeTwoPricedRootReplay Path_degreeTwoPricedRootReplay).comp placed
  let oldTable := (projectFirst addressedWordBits savedHostWordRosterBits).comp
    ((projectFirst words (prodBitEncoding Roots_degreeTwoPricedRootReplay Path_degreeTwoPricedRootReplay)).comp
      ((projectSecond boundHostStateBits (prodBitEncoding words (prodBitEncoding Roots_degreeTwoPricedRootReplay Path_degreeTwoPricedRootReplay))).comp
        ((projectSecond request data).comp old)))
  let cuts := prodBitEncoding (listBitEncoding projectedHostTokenBits) (listBitEncoding projectedHostTokenBits)
  let arc := (projectFirst degreeTwoWrappedArcsOutputBits (prodBitEncoding
    (prodBitEncoding (prodBitEncoding N_degreeTwoPricedRootReplay (prodBitEncoding archive rows)) rows)
    (prodBitEncoding boundHostStateBits (prodBitEncoding (prodBitEncoding addressedWordBits N_degreeTwoPricedRootReplay)
      (prodBitEncoding Path_degreeTwoPricedRootReplay (listBitEncoding N_degreeTwoPricedRootReplay)))))).comp host
  let aliases := (projectFirst projectedCornerPairOpenOutputBits cuts).comp
    ((projectSecond N_degreeTwoPricedRootReplay (prodBitEncoding projectedCornerPairOpenOutputBits cuts)).comp arc)
  let factors := (nativePassageLedgerProgram left right menu).comp oldTable
  exact (degreeTwoWrappedEndpointPaidFansProgram turn).comp (((time.fanout roots).fanout aliases).fanout factors)

attribute [local irreducible] degreeTwoPaidRootReplayProgram nativePassageLedgerProgram
  degreeTwoWrappedEndpointPaidFansProgram

/-- Write the price lists alongside the numbered successor. The
paid root replay is executed before reading the retained receipt. -/
def degreeTwoPricedRootReplayProgram (turn : E →* E) (left right : E) (menu : List Factors) :
    Program DegreeTwoPaidWrappedReplayInput _ Before (optionBitEncoding (prodBitEncoding Replay Prices)) :=
  (mapOptionWithRetained (degreeTwoRootPricesProgram turn left right menu) default).comp
    (degreeTwoPaidRootReplayProgram.fanout (Program.identity Before))

end SymPlGH.Record
