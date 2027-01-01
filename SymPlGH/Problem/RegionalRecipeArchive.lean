module

public import SymPlGH.Problem.Initial.InitialFoldedOwnerRecipeStore
public import SymPlGH.Problem.Numbered.NumberedRegionOwnerWrite
public import SymPlGH.Problem.Numbered.NumberedDetachedOwnerWrite
public import SymPlGH.Problem.Swept.SweptRegionOwnerRecipe
public import SymPlGH.Problem.Terminal.TerminalFoldedCoefficientRecord

/-!
# Regional recipes at stable coefficient addresses

The entrance contributes atlas leaves, the measured window
contributes cup leaves, and the paid writers add region or
detached recipes. The terminal lowering preserves these row kinds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted NativeSourceOneRoster
open CategoryTheory MonoidalCategory SymPlGH.PhysicalPassage

/-- Every folded owner in the archive has a sealed regional recipe. -/
def FoldedOwnerRecipeStore.UsesRegionalRecipes (store : FoldedOwnerRecipeStore) : Prop :=
  ∀ saved, FoldedOwnerRecipeEntry.folded saved ∉ store.1

end SymPlGH.Record
