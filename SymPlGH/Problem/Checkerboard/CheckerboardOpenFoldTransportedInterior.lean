module

public import SymPlGH.Problem.Folded.FoldedInteriorTransportedRoster
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldGathered

/-!
# Select the numbered folded decoder after paid source transport

The measured body supplies the original occupied sites. The old word
addresses give their transported labels, and the genuine source roster
selects the decoder for the same hub and saved loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage SymPlGH.TwoSorted

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (bank : CurrentBanks host right.Label left.Label)
  (leftRows : List (WordBlockRoute (Nat.card left.Label))) (leftDefault : WordBlockRoute (Nat.card left.Label))
  (rightRows : List (WordBlockRoute (Nat.card right.Label))) (rightDefault : WordBlockRoute (Nat.card right.Label))

abbrev Tail_checkerboardOpenFoldTransportedInterior := prodBitEncoding foldedVacuumPathsBits foldedInteriorVacuumInputBits
abbrev CheckerboardOpenFoldTransportedInterior.Named := listBitEncoding foldedVacuumSourceBits
open CheckerboardOpenFoldTransportedInterior
abbrev Keys_checkerboardOpenFoldTransportedInterior := listBitEncoding CurrentBanks.printedSlotBits

local notation "LeftNumber" => ActualCurrentBank.numbering left.finiteHost
local notation "RightNumber" => ActualCurrentBank.numbering right.finiteHost
local notation "State" => checkerboardReplayStateBits G k
local notation "Step" => fieldedCheckerboardStepBits
local notation "Move" => prodBitEncoding State Step
local notation "Reply" => optionBitEncoding State
local notation "Gather" => checkerboardOpenFoldGatheredProgram (sources := sources) (one := one) left right bank
local notation "Arrived" => foldedInteriorVacuumTransportProgram left right LeftNumber RightNumber leftRows leftDefault rightRows rightDefault

def vacuumKeysProgram : Program (List FoldedVacuumSource) (List CurrentBanks.PrintedSlot) Named Keys_checkerboardOpenFoldTransportedInterior :=
  mapFramedList ((projectSecond natBitEncoding CurrentBanks.printedSlotBits).comp
    (projectSecond natBitEncoding (prodBitEncoding natBitEncoding CurrentBanks.printedSlotBits)))

attribute [local irreducible] foldedInteriorVacuumTransportProgram checkerboardOpenFoldGatheredProgram

/-- A complete roster supplies the same bank selection, decoder write
and chronological receipt for each measured source reader. -/
def checkerboardOpenFoldFromRosterProgram {X : Type} (payload : BitEncoding X)
    (arrived : Program ((CheckerboardReplayState G k × FieldedCheckerboardStep) × X)
      (Option (List FoldedVacuumSource)) (prodBitEncoding Move payload) (optionBitEncoding Named)) (offset : ℕ) :
    Program ((CheckerboardReplayState G k × FieldedCheckerboardStep) × X)
      (Option (CheckerboardReplayState G k)) (prodBitEncoding Move payload) Reply := by
  let move := projectFirst Move payload
  let choose := ((Gather) offset).comp ((projectSecond Named Move).fanout
      (vacuumKeysProgram.comp (projectFirst Named Move)))
  let matched := (mapOptionWithRetained choose []).comp (arrived.fanout move)
  let result := (mapOptionProgram (projectSecond Named Reply) ([],none)).comp matched
  exact (optionGetD Reply none).comp result

/-- Read the complete transported roster before the common native
fold. A missing occupied source prevents emission. -/
def checkerboardOpenFoldTransportedInteriorProgram (offset : ℕ) :
    Program ((CheckerboardReplayState G k × FieldedCheckerboardStep) × (FoldedVacuumPaths × FoldedInteriorVacuumInput))
      (Option (CheckerboardReplayState G k)) (prodBitEncoding Move Tail_checkerboardOpenFoldTransportedInterior) Reply :=
  checkerboardOpenFoldFromRosterProgram (sources := sources) (one := one) left right bank Tail_checkerboardOpenFoldTransportedInterior
    ((Arrived).comp (projectSecond Move Tail_checkerboardOpenFoldTransportedInterior)) offset

attribute [local irreducible] checkerboardOpenFoldTransportedInteriorProgram checkerboardOpenFoldBankProgram
  CurrentBanks.retireRegion foldedWhiteStepSlotsProgram

end SymPlGH.Record
