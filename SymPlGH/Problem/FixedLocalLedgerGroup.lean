module

public import SymPlGH.Core.SUnitLedgerBasis
public import SymPlGH.Core.Finite.FiniteSUnitEquationHeight
public import SymPlGH.Core.ScalarLedgerCoordinates
public import Mathlib.Algebra.Group.Units.Equiv
public import SymPlGH.Problem.Local.LocalLedgerNativeTable

/-!
# One original coefficient ledger for the fixed local tables

The nonzero normalization of each realized local transition is a
field unit. These units share the ledger of the other fixed
constants, with conjugation defined on the same coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {Kind : Type} [Fintype Kind] {b : ℕ}
variable (arity : Kind → ℕ)
local notation "Tags[" n "]" => (Fin n → Fin (b+1))

end SymPlGH.Record
