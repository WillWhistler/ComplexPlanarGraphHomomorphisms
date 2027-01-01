module

public import SymPlGH.Problem.RegionalRecipeArchive
public import SymPlGH.Problem.Numbered.NumberedSweptRegionFold

/-!
# Regional recipe preservation through a measured sweep
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {Right Left : Type*} {nr nl : ℕ}
  (bank : CurrentBanks host Right Left) (right : Right ≃ Fin nr) (left : Left ≃ Fin nl)

private abbrev Reply := optionBitEncoding numberedFoldedReplayOwnersBits

local notation "Step" => numberedSweptRegionOwnerThreadProgram bank right left
local notation "Thread" => cappedThreadStep Reply numberedSweptRegionCommandBits (Step) none

attribute [local irreducible] numberedSweptRegionOwnerThreadProgram numberedSweptRegionOwnerStepProgram

end SymPlGH.Record
