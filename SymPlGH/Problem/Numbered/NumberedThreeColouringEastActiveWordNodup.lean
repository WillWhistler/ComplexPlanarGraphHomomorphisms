module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringEastActiveWord

/-!
# Distinctness of the active east-target words

East and west targets have independent tags, and complete columns
occupy disjoint column intervals. These finite-list facts discharge
the nodup premises of the abstract first-return update theorems.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringEastActiveWord

/-- The column of a target. -/
def Target.column : Target → ℕ
  | .east _ column | .west _ column => column

end SymPlGH.Problem.NumberedThreeColouringEastActiveWord
