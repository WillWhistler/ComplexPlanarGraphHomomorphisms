module

public import SymPlGH.Problem.Initial.InitialNumberedFoldedReplayOwners
public import SymPlGH.Problem.Initial.InitialLiveFoldedReplayFit

/-!
# Read the compact original coefficient indices of the paid seed
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2700

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeSourceOneRoster

variable {l r : ℕ} (P : Presentation l r)

attribute [local irreducible] initialNumberedFoldedReplayOwnersProgram
  initialLiveFoldedReplayOwnersProgram initialLiveOwnerIndexProgram initialFoldedOwnerRecipeStoreProgram

end SymPlGH.Record
