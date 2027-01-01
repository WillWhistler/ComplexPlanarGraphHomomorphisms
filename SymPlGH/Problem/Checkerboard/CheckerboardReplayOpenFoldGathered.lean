module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldBank
public import SymPlGH.Problem.GatheredCurrentSlotProgram

/-!
# Select the folded decoder after gathering the placed vacua

The roster is in the physical order of the old interior. The hub
uses the normalized current of its own shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
variable {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
variable (bank : CurrentBanks host right.Label left.Label)

abbrev N_checkerboardReplayOpenFoldGathered := natBitEncoding
abbrev O_checkerboardReplayOpenFoldGathered := optionBitEncoding N_checkerboardReplayOpenFoldGathered
abbrev CheckerboardReplayOpenFoldGathered.Labels := prodBitEncoding O_checkerboardReplayOpenFoldGathered O_checkerboardReplayOpenFoldGathered
open CheckerboardReplayOpenFoldGathered
abbrev CheckerboardReplayOpenFoldGathered.Roster := listBitEncoding CurrentBanks.printedSlotBits
abbrev CheckerboardReplayOpenFoldGathered.Step := fieldedCheckerboardStepBits
local notation "State" => checkerboardReplayStateBits G k
local notation "Move" => prodBitEncoding State Step
local notation "Reply" => optionBitEncoding State
local notation "Context" => prodBitEncoding Labels Move

local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right
local notation "leftNum" => ActualCurrentBank.numbering left.finiteHost
local notation "rightNum" => ActualCurrentBank.numbering right.finiteHost

set_option maxRecDepth 2550 in
def selectGatheredFoldProgram (offset : ℕ) : Program
    ((Option ℕ × Option ℕ) × (CheckerboardReplayState G k × FieldedCheckerboardStep))
    (Option (CheckerboardReplayState G k)) Context Reply := by
  let labels := projectFirst Labels Move
  let move := projectSecond Labels Move
  let flags := foldedWhiteStepSlotsProgram.comp ((projectSecond State Step).comp move)
  let entry := (projectFirst N_checkerboardReplayOpenFoldGathered (prodBitEncoding N_checkerboardReplayOpenFoldGathered (prodBitEncoding N_checkerboardReplayOpenFoldGathered boolBitEncoding))).comp flags
  let shore := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (parity.comp entry)
  let chosen := (selectByBool O_checkerboardReplayOpenFoldGathered).comp (shore.fanout labels)
  exact (Read offset).comp (move.fanout chosen)

attribute [local irreducible] checkerboardOpenFoldBankProgram foldedWhiteStepSlotsProgram
    CurrentBanks.gatherSlotsProgram

set_option maxRecDepth 2600 in
/-- Fold the original ordered vacuum numerals, then issue the
decoder for the resulting gathered slot at the numbered hub. -/
def checkerboardOpenFoldGatheredProgram (offset : ℕ) :
    Program ((CheckerboardReplayState G k × FieldedCheckerboardStep) × List CurrentBanks.PrintedSlot)
      (Option (CheckerboardReplayState G k)) (prodBitEncoding Move Roster) Reply := by
  let labels := prodBitEncoding O_checkerboardReplayOpenFoldGathered O_checkerboardReplayOpenFoldGathered
  let gather := (bank.gatherSlotsProgram rightNum leftNum).comp (projectSecond Move Roster)
  let before := projectFirst Move Roster
  let apply := (mapOptionWithRetained (selectGatheredFoldProgram (sources := sources) (one := one) left right offset)
    (none,none)).comp (gather.fanout before)
  let selected := (mapOptionProgram (projectSecond labels Reply) ((none,none),none)).comp apply
  exact (optionGetD Reply none).comp selected

end SymPlGH.Record
