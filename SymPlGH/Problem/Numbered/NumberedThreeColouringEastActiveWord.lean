module

public import Mathlib.Tactic

/-!
# Active east-target words for the lower-triangular grid

After the south joins, each column has an exterior cyclic order of
unconsumed east and west signal targets. The row-major east packet
updates these words by removing one east and one west target. The
formula below exposes the adjacent target pair at every repeated
column gap. It is a purely finite-list statement; the separate
boundary embedding proves how such words act on the actual map.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringEastActiveWord

/-- An east or west target at a cell. -/
inductive Target where
  | east (row column : ℕ)
  | west (row column : ℕ)
deriving DecidableEq, Repr

end SymPlGH.Problem.NumberedThreeColouringEastActiveWord
