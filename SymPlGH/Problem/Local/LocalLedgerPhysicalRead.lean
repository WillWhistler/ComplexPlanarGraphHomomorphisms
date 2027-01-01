module

public import SymPlGH.Problem.Local.LocalLedgerStencil

/-!
# The original field read of a local ledger stencil

The finite stencil reads the normalized rows. Semilinearity puts
each original child scale back once, in its chosen orientation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open scoped BigOperators

variable {G : Type} [CommGroup G] {k b w : ℕ} {K : Type} [Field K]

local notation "E" => ScalarLedger G k
local notation "Tag" => Fin (b+1)
local notation "Cell" => Tag × E
local notation "Table" => (Fin w → Tag) → Option (Fin b × E)

end SymPlGH.Record
