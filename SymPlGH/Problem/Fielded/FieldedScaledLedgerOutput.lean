module

public import SymPlGH.Problem.Fielded.FieldedLedgerOutput

/-!
# Convert a fielded answer after applying an exact coefficient
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.TwoSorted
open scoped NumberField BigOperators

variable {l r d k : ℕ} {Context : Type} (X : SymPlGH.TwoSorted.Presentation l r) (bits : BitEncoding Context)

private abbrev Q := X.field.toMatrixValuePresentation d
private abbrev K := (Q (d := d) X).K
private abbrev Ledger := (Q (d := d) X).fieldLedgerValueBits k

end SymPlGH.Record
