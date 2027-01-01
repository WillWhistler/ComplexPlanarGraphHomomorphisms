module

public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldOwnerClient
public import SymPlGH.Problem.Live.LiveFoldedOwnerAppend

/-!
# Commit the folded coefficient and replace the retired live rows
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2300

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

/-- The measured fold prepares any structural coefficients, reads the
body and its transported sources, and identifies the retired owner sites. -/
abbrev FoldedLiveRequest := FoldedOwnerRecipeStore × (FoldedOwnerRecipeInput × List ℕ)

abbrev Sites_checkerboardOpenFoldLiveOwners := listBitEncoding natBitEncoding
abbrev CheckerboardOpenFoldLiveOwners.Recipe := foldedOwnerRecipeInputBits
open CheckerboardOpenFoldLiveOwners
abbrev CheckerboardOpenFoldLiveOwners.Store := foldedOwnerRecipeStoreBits
abbrev CheckerboardOpenFoldLiveOwners.Owners := liveFoldedOwnersBits
abbrev CheckerboardOpenFoldLiveOwners.Step := fieldedCheckerboardStepBits
private abbrev Directory := listBitEncoding foldedOwnerVacuumRowBits

/-- The bit encoding of `FoldedLiveRequest`. -/
abbrev foldedLiveRequestBits : BitEncoding FoldedLiveRequest :=
  prodBitEncoding Store (prodBitEncoding Recipe Sites_checkerboardOpenFoldLiveOwners)

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
variable {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
variable {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
variable {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
variable {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
variable (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
variable (bank : CurrentBanks host right.Label left.Label)

/-- The bit encoding of live replay cuts. -/
abbrev foldedLiveReplayCutBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) Owners) Step

variable (prepare : Program ((CheckerboardReplayState G k × LiveFoldedOwners) × FieldedCheckerboardStep)
  FoldedLiveRequest (foldedLiveReplayCutBits G k) foldedLiveRequestBits)

local notation "Core" => CheckerboardReplayState G k
local notation "State" => checkerboardReplayStateBits G k
local notation "Cut" => foldedLiveReplayCutBits G k
local notation "Pair" => prodBitEncoding (State) Owners
local notation "Value" => ((Core × LiveFoldedOwners) × FieldedCheckerboardStep)
local notation "Cook" => checkerboardFoldedOwnerRecipeProgram (G := G) (k := k) bank
  (ActualCurrentBank.numbering right.finiteHost) (ActualCurrentBank.numbering left.finiteHost)
local notation "Gather" => bank.gatherSlotsProgram (ActualCurrentBank.numbering right.finiteHost)
  (ActualCurrentBank.numbering left.finiteHost)
local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right

private abbrev Prepared := prodBitEncoding foldedLiveRequestBits Directory

attribute [local irreducible] checkerboardOpenFoldBankProgram checkerboardFoldedOwnerRecipeProgram


end SymPlGH.Record
