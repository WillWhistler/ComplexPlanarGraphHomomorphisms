module

public import SymPlGH.Problem.Local.LocalLedgerPhysicalRead

/-!
# Fixed transition constants from realised local rows

The table is populated at precisely the tuples of lines realised
together by one native constructor. A common scalar drops out of
the contraction before the output row is read in its fixed bank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation
open scoped BigOperators Classical

variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] {w b : ℕ}
  {X : Fin w → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

local notation "Tag" => Fin (b+1)
local notation "Tags" => Fin w → Tag

end SymPlGH.Record
