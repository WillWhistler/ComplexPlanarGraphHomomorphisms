module

public import SymPlGH.Problem.Checkerboard.CheckerboardOpenFoldIssuedReceipt
public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldCounts

/-!
# The open-fold sweep publishes the receipt of its paid bank read
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2850

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (bank : CurrentBanks host right.Label left.Label)

private abbrev N := natBitEncoding
abbrev CheckerboardRegionPayment.Step := fieldedCheckerboardStepBits
open CheckerboardRegionPayment
abbrev CheckerboardRegionPayment.Numbered := numberedFoldedReplayOwnersBits
abbrev Data_checkerboardRegionPayment := foldedRegionReplayDataBits
private abbrev Measured := foldedRegionMeasuredCutBits
private abbrev Prepared := foldedRegionPreparedCutBits
private abbrev Receipt := checkerboardReplayOpenFoldReceiptBits
private abbrev Reply := optionBitEncoding Numbered
local notation "Core" => CheckerboardReplayState G k
local notation "State" => checkerboardReplayStateBits G k
local notation "Pair" => prodBitEncoding State Numbered
local notation "Cut" => prodBitEncoding Pair Step
local notation "Value" => ((Core × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
local notation "Bank" => bank.gatherSlotsProgram (ActualCurrentBank.numbering right.finiteHost)
  (ActualCurrentBank.numbering left.finiteHost)
local notation "Read" => checkerboardOpenFoldBankProgram (sources := sources) (one := one) left right
local notation "Write" => numberedRegionOwnerWriteProgram bank (ActualCurrentBank.numbering right.finiteHost)
  (ActualCurrentBank.numbering left.finiteHost)

variable (measure : Program ((CheckerboardReplayState G k × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
  FoldedRegionReplayData (prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k) Numbered) Step) Data_checkerboardRegionPayment)


attribute [local irreducible] checkerboardOpenFoldBankProgram checkerboardOpenFoldRegionCoreProgram
  checkerboardOpenFoldRegionOwnerProgram CurrentBanks.gatherSlotsProgram

variable {Kind : Type} {a w cols count : ℕ} (kindBits : BitEncoding Kind)
  (kinds : StripColumnKinds Kind cols) (ports : Fin 2 ↪ Fin w)
  (stencil : Fin count → Bool → DecoderOwnerStencil Kind a cols)
  (route : Fin count → Bool → WordBlockRoute cols)

local notation "Owners" => NumberedWordReplayOwners OriginalDecoderOccurrences Kind a w cols
local notation "WordBits" => numberedWordReplayOwnersBits (a := a) (w := w) (cols := cols)
  originalDecoderOccurrencesBits kindBits
local notation "WordCut" => ((Core × Owners) × FieldedCheckerboardStep)
local notation "WordCutBits" => prodBitEncoding (prodBitEncoding State (WordBits)) Step
local notation "Reader" => checkerboardOpenFoldReceiptReadProgram (sources := sources) (one := one) left right
local notation "Regional" => checkerboardOpenFoldRegionCutProgram (sources := sources) (one := one)
  left right bank measure

end SymPlGH.Record
