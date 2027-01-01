module

public import SymPlGH.Problem.Folded.FoldedRegionCutWindowRead
public import SymPlGH.Problem.RegionalRecipeSweeps
public import SymPlGH.Problem.OpenFoldRegionalRecipes

/-!
# Retain numbered coefficients at their original archive addresses
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.NativeOwner SymPlGH.TwoSorted

section Swept

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ} (bank : CurrentBanks host Right Left)
  (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

private abbrev Reply := optionBitEncoding numberedFoldedReplayOwnersBits
local notation "Step" => numberedSweptRegionOwnerThreadProgram bank right left
local notation "Thread" => cappedThreadStep Reply numberedSweptRegionCommandBits (Step) none

attribute [local irreducible] numberedSweptRegionOwnerThreadProgram numberedSweptRegionOwnerStepProgram

end Swept

section Folded

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k l r : ℕ}
  {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {CL : NativeUniformCodeModel R false lc embed} {CR : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData CL) (right : NativeBankShoreData CR)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  (bank : CurrentBanks host right.Label left.Label)

local notation "Core" => CheckerboardReplayState G k
local notation "Value" => ((Core × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
local notation "CutBits" => prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
  numberedFoldedReplayOwnersBits) fieldedCheckerboardStepBits

end Folded

end SymPlGH.Record
