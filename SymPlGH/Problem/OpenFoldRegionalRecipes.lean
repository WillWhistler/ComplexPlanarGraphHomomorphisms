module

public import SymPlGH.Problem.RegionalRecipeArchive
public import SymPlGH.Problem.Checkerboard.CheckerboardRegionPersistentWrite

/-!
# Regional recipes through the paid open fold
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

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

private abbrev Core (G : Type) [CommGroup G] (k : ℕ) := CheckerboardReplayState G k
local notation "Value" => ((Core G k × NumberedFoldedReplayOwners) × FieldedCheckerboardStep)
local notation "CutBits" => prodBitEncoding (prodBitEncoding (checkerboardReplayStateBits G k)
  numberedFoldedReplayOwnersBits) fieldedCheckerboardStepBits
local notation "Region" => checkerboardOpenFoldRegionCutProgram (sources := sources) (one := one) left right bank
local notation "AtData" => checkerboardOpenFoldRegionCutAtDataProgram (sources := sources) (one := one) left right bank

end SymPlGH.Record
