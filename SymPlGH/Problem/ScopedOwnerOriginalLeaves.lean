module

public import SymPlGH.Problem.ScopedOwnerResidualKeys
public import SymPlGH.Problem.Initial.InitialDenseCoefficientHandles
public import SymPlGH.Problem.RegionalArchivePrefix
public import SymPlGH.Problem.Numbered.NumberedSweptRegionStepRead
public import SymPlGH.Problem.Terminal.TerminalFoldedCoefficientRecord

/-!
# Original coefficient reads in the complementary host
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.OldOwnerMacroSockets

open SymPlGH.Record SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeSourceOneRoster SymPlGH.NativeOwner CategoryTheory MonoidalCategory

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}
  {layout : CheckerboardMacroPlacement} {owners : Set Site} {wires : Set Wire}
  (read : A.OldOwnerMacroSockets layout owners wires)

/-- The part evaluated within the host keeps each original leaf at
its immutable entrance handle. This includes the split trace parents. -/
def ReadsOriginalResidualOwners (original : ℕ) (current : NumberedFoldedReplayOwners) : Prop :=
  ∀ key ∈ read.residualKeys, key < original ∧
    current.1.2.1[key]? = some (some key) ∧ current.1.1.1.1[key]? = some (.inl key)

attribute [local irreducible] initialNumberedFoldedReplayOwnersProgram
  initialLiveFoldedReplayOwnersProgram initialFoldedOwnerRecipeStoreProgram
  emittedSquareCoefficientRowsProgram installNumberedOwnerRecipeProgram

variable {Site' Wire' : Type} {Port' : Site' → Type} {B : NativeSeamPlacement R Port' Wire'}
  {nextLayout : CheckerboardMacroPlacement} {nextOwners : Set Site'} {nextWires : Set Wire'}
  (next : B.OldOwnerMacroSockets nextLayout nextOwners nextWires)

variable {Cat : Type*} [Category* Cat] [MonoidalCategory Cat] {host : Bool → Cat}
  {Right Left : Type*} {nr nl : ℕ} {bank : CurrentBanks host Right Left}
  {right : Right ≃ Fin nr} {left : Left ≃ Fin nl}

variable {Kind : Type} {a w cols : ℕ}

end SymPlGH.TwoSorted.NativeSeamPlacement.OldOwnerMacroSockets
