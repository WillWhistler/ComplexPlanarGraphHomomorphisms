module

public import SymPlGH.Problem.Numbered.NumberedRegionOwnerWrite
public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldOwnerClient

/-!
# Replay the paid open fold on its whole measured region

The core selects a decoder using the transported sources. The paired
owner write reads that same receipt and stores the sealed components,
earlier coefficient references and surviving source on stable names.
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2900
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

/-- The replay data of a measured folded region. -/
abbrev FoldedRegionReplayData :=
  FoldedRegionMeasuredCut × (List FoldedVacuumSource × List FoldedVacuumSource)

abbrev CheckerboardOpenFoldRegionCut.Roster := listBitEncoding foldedVacuumSourceBits
open CheckerboardOpenFoldRegionCut
abbrev Rosters := prodBitEncoding Roster Roster

/-- The bit encoding of `FoldedRegionReplayData`, as pairs of `foldedRegionMeasuredCutBits` and
    `Rosters`. -/
abbrev foldedRegionReplayDataBits : BitEncoding FoldedRegionReplayData :=
  prodBitEncoding foldedRegionMeasuredCutBits Rosters

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (bank : CurrentBanks host right.Label left.Label)

abbrev N_checkerboardOpenFoldRegionCut := natBitEncoding
abbrev CheckerboardOpenFoldRegionCut.Step := fieldedCheckerboardStepBits
abbrev CheckerboardOpenFoldRegionCut.Numbered := numberedFoldedReplayOwnersBits
abbrev Data_checkerboardOpenFoldRegionCut := foldedRegionReplayDataBits
abbrev CheckerboardOpenFoldRegionCut.Measured := foldedRegionMeasuredCutBits
abbrev Prepared_checkerboardOpenFoldRegionCut := foldedRegionPreparedCutBits
abbrev CheckerboardOpenFoldRegionCut.Receipt := checkerboardReplayOpenFoldReceiptBits
abbrev CheckerboardOpenFoldRegionCut.Reply := optionBitEncoding Numbered
local notation "Core" => CheckerboardReplayState G k
local notation "State" => checkerboardReplayStateBits G k
local notation "Pair" => prodBitEncoding State Numbered
local notation "Cut" => prodBitEncoding Pair Step
local notation "Value" => ((Core × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
local notation "AtData" => Value × FoldedRegionReplayData
local notation "AtDataBits" => prodBitEncoding Cut Data_checkerboardOpenFoldRegionCut
local notation "Bank" => bank.gatherSlotsProgram (ActualCurrentBank.numbering right.finiteHost)
  (ActualCurrentBank.numbering left.finiteHost)
local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right
local notation "Write" => numberedRegionOwnerWriteProgram bank (ActualCurrentBank.numbering right.finiteHost)
  (ActualCurrentBank.numbering left.finiteHost)

variable (measure : Program ((CheckerboardReplayState G k × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
  FoldedRegionReplayData (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) Numbered) Step) Data_checkerboardOpenFoldRegionCut)

attribute [local irreducible] checkerboardOpenFoldGatheredProgram numberedRegionOwnerWriteProgram
  foldedRegionPrepareCutProgram lastFoldedRecipeReceiptProgram

variable {Body : Type} (bodyBits : BitEncoding Body)

local notation "BodyData" => Body × (List FoldedVacuumSource × List FoldedVacuumSource)
local notation "BodyDataBits" => prodBitEncoding bodyBits Rosters
local notation "AtBodyBits" => prodBitEncoding Cut (BodyDataBits)

def checkerboardOpenFoldRegionCoreAtBodyProgram (offset : ℕ) :
    Program (Value × BodyData) (Option Core) (AtBodyBits) (optionBitEncoding State) := by
  let input := projectFirst Cut (BodyDataBits)
  let core := (projectFirst State Numbered).comp ((projectFirst Pair Step).comp input)
  let read := core.fanout ((projectSecond Pair Step).comp input)
  let moved := (projectSecond Roster Roster).comp
    ((projectSecond bodyBits Rosters).comp (projectSecond Cut (BodyDataBits)))
  let slot := (projectSecond N_checkerboardOpenFoldRegionCut CurrentBanks.printedSlotBits).comp
    (projectSecond N_checkerboardOpenFoldRegionCut (prodBitEncoding N_checkerboardOpenFoldRegionCut CurrentBanks.printedSlotBits))
  exact (checkerboardOpenFoldGatheredProgram (sources := sources) (one := one) left right bank offset).comp
    (read.fanout ((mapFramedList slot).comp moved))

/-- The program computing the core of the folded region. -/
def checkerboardOpenFoldRegionCoreProgram (offset : ℕ) :
    Program Value (Option Core) Cut (optionBitEncoding State) :=
  (checkerboardOpenFoldRegionCoreAtBodyProgram (sources := sources) (one := one) left right bank Measured offset).comp
    ((Program.identity Cut).fanout measure)

abbrev CheckerboardOpenFoldRegionCut.Kept := prodBitEncoding Numbered Rosters
abbrev ResultData := prodBitEncoding Prepared_checkerboardOpenFoldRegionCut Kept

def writeSealedRegionAtReceiptProgram :
    Program (CheckerboardReplayOpenFoldReceipt × (FoldedRegionPreparedCut ×
        (NumberedFoldedReplayOwners × (List FoldedVacuumSource × List FoldedVacuumSource))))
      (Option NumberedFoldedReplayOwners) (prodBitEncoding Receipt ResultData) Reply := by
  let receipt := projectFirst Receipt ResultData
  let result := projectSecond Receipt ResultData
  let prepared := (projectFirst Prepared_checkerboardOpenFoldRegionCut Kept).comp result
  let keep := (projectSecond Prepared_checkerboardOpenFoldRegionCut Kept).comp result
  let old := (projectFirst Numbered Rosters).comp keep
  let rows := (projectSecond Numbered Rosters).comp keep
  exact (Write).comp (old.fanout (prepared.fanout (receipt.fanout rows)))

variable (prepare : Program (NumberedFoldedReplayOwners × Body) (Option FoldedRegionPreparedCut)
  (prodBitEncoding Numbered bodyBits) (optionBitEncoding Prepared_checkerboardOpenFoldRegionCut))

def checkerboardOpenFoldRegionOwnerAtBodyProgram :
    Program (Core × (Value × BodyData)) (Option NumberedFoldedReplayOwners)
      (prodBitEncoding State (AtBodyBits)) Reply := by
  let next := projectFirst State (AtBodyBits)
  let request := projectSecond State (AtBodyBits)
  let before := (projectFirst Cut (BodyDataBits)).comp request
  let old := (projectSecond State Numbered).comp ((projectFirst Pair Step).comp before)
  let data := (projectSecond Cut (BodyDataBits)).comp request
  let body := (projectFirst bodyBits Rosters).comp data
  let rows := (projectSecond bodyBits Rosters).comp data
  let prepared := prepare.comp (old.fanout body)
  let picked := (lastFoldedRecipeReceiptProgram (G := G) (k := k)).comp
    ((replayPaymentListProgram (G := G) (k := k)).comp next)
  let carried := prodBitEncoding (optionBitEncoding Receipt) Kept
  let side := projectSecond Prepared_checkerboardOpenFoldRegionCut carried
  let receipt := (projectFirst (optionBitEncoding Receipt) Kept).comp side
  let work := (projectFirst Prepared_checkerboardOpenFoldRegionCut carried).fanout ((projectSecond (optionBitEncoding Receipt) Kept).comp side)
  let atReceipt := (bindOptionWithRetained (writeSealedRegionAtReceiptProgram left right bank) default).comp
    (receipt.fanout work)
  exact (bindOptionWithRetained atReceipt default).comp (prepared.fanout (picked.fanout (old.fanout rows)))

/-- The program computing the owners of the folded region. -/
def checkerboardOpenFoldRegionOwnerProgram :
    Program (Core × Value) (Option NumberedFoldedReplayOwners) (prodBitEncoding State Cut) Reply :=
  let before := projectSecond State Cut
  (checkerboardOpenFoldRegionOwnerAtBodyProgram left right bank Measured foldedRegionPrepareCutProgram).comp
    ((projectFirst State Cut).fanout (before.fanout (measure.comp before)))

/-- The program computing the core and owners of the folded region. -/
def checkerboardOpenFoldRegionCutProgram (offset : ℕ) :
    Program Value (Option (Core × NumberedFoldedReplayOwners)) Cut (optionBitEncoding Pair) :=
  checkerboardOwnerCutProgram Numbered
    (checkerboardOpenFoldRegionCoreProgram (sources := sources) (one := one) left right bank measure offset)
    (checkerboardOpenFoldRegionOwnerProgram left right bank measure) default

set_option maxRecDepth 3150 in
/-- Use the same bank and sealed owner writer with an explicitly
printed measurement. This lets the first cut keep its source input. -/
def checkerboardOpenFoldRegionCutAtDataProgram (offset : ℕ) :
    Program AtData (Option (Core × NumberedFoldedReplayOwners)) (AtDataBits) (optionBitEncoding Pair) :=
  followWithOptionalWrite
    (checkerboardOpenFoldRegionCoreAtBodyProgram (sources := sources) (one := one) left right bank Measured offset)
    (checkerboardOpenFoldRegionOwnerAtBodyProgram left right bank Measured foldedRegionPrepareCutProgram)
    (default : Core) default

attribute [local irreducible] checkerboardOpenFoldRegionCoreProgram checkerboardOpenFoldRegionOwnerProgram
  checkerboardOpenFoldRegionCutProgram checkerboardOpenFoldBankProgram checkerboardOwnerCutProgram
      CurrentBanks.gatherSlotsProgram

end SymPlGH.Record
