module

public import SymPlGH.Problem.Native.NativeLedgerRecordProgram
public import SymPlGH.Problem.Fielded.FieldedScaledLedgerOutput

/-!
# Exact evaluation from a native record of a fielded graph

The entry and witness programs produce a compressed corrected sum.
The original marked graph pays to materialize that sum after the
entrance correction has been applied.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Statement PlanarCounting.Statement
open scoped NumberField BigOperators

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
variable {l r d k : ℕ} {Context : Type}
variable (X : Presentation l r) (bits : BitEncoding Context)

local notation "P" => X.field.toMatrixValuePresentation d
local notation "K" => SymPlGH.Statement.Presentation.K (X.field.toMatrixValuePresentation d)
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

end SymPlGH.TwoSorted
