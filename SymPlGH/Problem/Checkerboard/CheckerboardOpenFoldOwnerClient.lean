module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOwnerClient
public import SymPlGH.Problem.Folded.FoldedOwnerRecipeEarlierRefs
public import SymPlGH.Problem.Folded.FoldedIndexedCoefficientOwners
public import SymPlGH.Problem.Checkerboard.CheckerboardFoldedOwnerRecipe
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldGathered
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldReceiptRead

/-!
# Replay the open fold and retain its coefficient recipe together
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2600

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
variable {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
variable (bank : CurrentBanks host right.Label left.Label)

/-- The bit encoding of owner replay cuts. -/
abbrev foldedOwnerReplayCutBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) foldedOwnerRecipeStoreBits)
      fieldedCheckerboardStepBits

variable (body : Program ((CheckerboardReplayState G k × FoldedOwnerRecipeStore) × FieldedCheckerboardStep)
  FoldedOwnerRecipeInput (foldedOwnerReplayCutBits G k) foldedOwnerRecipeInputBits)

private abbrev N := natBitEncoding
private abbrev State := checkerboardReplayStateBits G k
private abbrev Store := foldedOwnerRecipeStoreBits
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Request := foldedOwnerRecipeInputBits
private abbrev Sources := listBitEncoding foldedVacuumSourceBits
private abbrev Slots := listBitEncoding CurrentBanks.printedSlotBits
private abbrev Index := listBitEncoding (optionBitEncoding N)
private abbrev Roster := prodBitEncoding Sources Sources
private abbrev Tail := prodBitEncoding Index Roster
local notation "Core" => CheckerboardReplayState G k
local notation "CoreBits" => State (G := G) (k := k)
local notation "Pair" => prodBitEncoding (CoreBits) Store
local notation "Move" => foldedOwnerReplayCutBits G k
local notation "Value" => ((Core × FoldedOwnerRecipeStore) × FieldedCheckerboardStep)
local notation "Cook" => checkerboardFoldedOwnerRecipeProgram (G := G) (k := k) bank
  (ActualCurrentBank.numbering right.finiteHost) (ActualCurrentBank.numbering left.finiteHost)
local notation "Gather" => bank.gatherSlotsProgram (ActualCurrentBank.numbering right.finiteHost)
  (ActualCurrentBank.numbering left.finiteHost)
local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right

attribute [local irreducible] checkerboardOpenFoldBankProgram checkerboardOpenFoldGatheredProgram

section BodyRead

variable {Input : Type} {bits : BitEncoding Input}

end BodyRead

attribute [local irreducible] checkerboardFoldedOwnerRecipeProgram

end SymPlGH.Record
