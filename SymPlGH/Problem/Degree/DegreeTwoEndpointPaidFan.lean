module

public import SymPlGH.Problem.Degree.DegreeTwoEndpointFans
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanValue
public import SymPlGH.Problem.PhysicalCopyFanCorrection
public import SymPlGH.Problem.Projected.ProjectedCornerPairOpen

/-!
# The paid fan of each wrapped degree-two endpoint

The source of a visit is its old address in the enlarged registry.
The original endpoint selects the old root contour, and its signed
source word pays the reverse and mate operations on those arms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_degreeTwoEndpointPaidFan := natBitEncoding
abbrev Names_degreeTwoEndpointPaidFan := listBitEncoding N_degreeTwoEndpointPaidFan
abbrev DegreeTwoEndpointPaidFan.Step := fieldedCheckerboardStepBits
open DegreeTwoEndpointPaidFan
abbrev Roots_degreeTwoEndpointPaidFan := rootRosterBits
abbrev DegreeTwoEndpointPaidFan.Clock := prodBitEncoding Step Roots_degreeTwoEndpointPaidFan
abbrev Mark_degreeTwoEndpointPaidFan := liveHostProjectorMarkBits
abbrev PortRowBits := listBitEncoding physicalRootPortBits
abbrev DegreeTwoEndpointPaidFan.Visit := prodBitEncoding N_degreeTwoEndpointPaidFan N_degreeTwoEndpointPaidFan
abbrev DegreeTwoEndpointPaidFan.Visits := listBitEncoding Visit
abbrev DegreeTwoEndpointPaidFan.Opened := projectedCornerPairOpenOutputBits
abbrev DegreeTwoEndpointPaidFan.Registry := prodBitEncoding Mark_degreeTwoEndpointPaidFan Names_degreeTwoEndpointPaidFan
abbrev DegreeTwoEndpointPaidFan.Receipt := blackBigonStripReceiptBits

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
local notation "E" => ScalarLedger G k
local notation "Ledger" => scalarLedgerBits G k
local notation "Factors" => NativePassageFactors E
local notation "Rows" => listBitEncoding (nativePassageFactorsBits G k)
local notation "Request" => prodBitEncoding Clock (prodBitEncoding Registry Rows)
local notation "Input" => prodBitEncoding Request Visit
local notation "Source" => (FieldedCheckerboardStep × RootRoster) × ((LiveHostProjectorMark × List ℕ) × List Factors)
local notation "Paid" => BlackBigonStackPaidFan G k
local notation "Output" => optionBitEncoding (blackBigonStackPaidFanBits G k)

/-- Use the original root selected by the flag of this opening. -/
def degreeTwoEndpointPaidFanProgram (turn : E →* E) : Program (Source × (ℕ × ℕ)) (Option Paid) Input Output := by
  let query := projectFirst Request Visit
  let visit := projectSecond Request Visit
  let clock := (projectFirst Clock (prodBitEncoding Registry Rows)).comp query
  let data := (projectSecond Clock (prodBitEncoding Registry Rows)).comp query
  let source := (projectFirst Registry Rows).comp data
  let mark := (projectFirst Mark_degreeTwoEndpointPaidFan Names_degreeTwoEndpointPaidFan).comp source
  let registry := (projectSecond Mark_degreeTwoEndpointPaidFan Names_degreeTwoEndpointPaidFan).comp source
  let fan := (projectSecond PortRowBits PortRowBits).comp
    (degreeTwoEndpointFanProgram.comp (clock.fanout ((projectSecond boolBitEncoding N_degreeTwoEndpointPaidFan).comp mark)))
  let old := (projectFirst N_degreeTwoEndpointPaidFan N_degreeTwoEndpointPaidFan).comp visit
  let fresh := (projectSecond N_degreeTwoEndpointPaidFan N_degreeTwoEndpointPaidFan).comp visit
  let receipt : Program _ _ Input Receipt := mark.fanout
    (registry.fanout (old.fanout (fresh.fanout (successor.comp fresh))))
  let scales := (blackBigonSeamFanTapePaymentsProgram turn).comp (receipt.fanout
      ((projectSecond Registry Rows).comp data))
  let pay := (optionGetD (prodBitEncoding Ledger Ledger) (1,1)).comp scales
  let correction := physicalCopyFanCorrectionProgram.comp (fan.fanout ((constant Input Ledger 1).fanout pay))
  let written := (optionSome (blackBigonStackPaidFanBits G k)).comp (receipt.fanout (fan.fanout correction))
  exact (selectByBool Output).comp (((optionIsSome (prodBitEncoding Ledger Ledger)).comp scales).fanout
    (written.fanout (constant Input Output none)))

attribute [local irreducible] blackBigonSeamFanTapePaymentsProgram physicalCopyFanCorrectionProgram
    degreeTwoEndpointFanProgram

abbrev ClockWithAliases := prodBitEncoding Clock Opened
local notation "Common" => prodBitEncoding ClockWithAliases Rows
local notation "Results" => listBitEncoding Output

/-- Run both priced visit lists in the order of their two openings.
Both read original root contours and the one emitted alias registry. -/
def degreeTwoWrappedEndpointPaidFansProgram (turn : E →* E) :
    Program (((FieldedCheckerboardStep × RootRoster) × ProjectedCornerPairOpenOutput) × List Factors)
      (List (Option Paid) × List (Option Paid)) Common (prodBitEncoding Results Results) := by
  let request := projectFirst ClockWithAliases Rows
  let clock := (projectFirst Clock Opened).comp request
  let aliases := (projectSecond Clock Opened).comp request
  let visitBank := prodBitEncoding Visits Visits
  let trail := prodBitEncoding (listBitEncoding projectedHostTokenBits) visitBank
  let registry := (projectFirst Names_degreeTwoEndpointPaidFan trail).comp aliases
  let visits := (projectSecond (listBitEncoding projectedHostTokenBits) visitBank).comp
    ((projectSecond Names_degreeTwoEndpointPaidFan trail).comp aliases)
  let step := (projectFirst Step Roots_degreeTwoEndpointPaidFan).comp clock
  let opened := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let retired := originalProjectedHostMarkProgram.comp (degreeTwoStepAnchorProgram.comp step)
  let factors := projectSecond ClockWithAliases Rows
  let replay (mark : Program _ _ Common Mark_degreeTwoEndpointPaidFan) (bank : Program _ _ Common Visits) :=
    (retainedWordRow (degreeTwoEndpointPaidFanProgram turn)).comp
      ((clock.fanout ((mark.fanout registry).fanout factors)).fanout bank)
  exact (replay opened ((projectFirst Visits Visits).comp visits)).fanout
    (replay retired ((projectSecond Visits Visits).comp visits))

attribute [local irreducible] degreeTwoEndpointPaidFanProgram

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n}

end SymPlGH.Record
