module

public import SymPlGH.Problem.Native.NativeLedgerRecordProgram
public import SymPlGH.Problem.Record.RecordActiveClient
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Partition evaluation on the active record coordinates
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 2200

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted PlanarCounting.Statement
open scoped Classical NumberField BigOperators

variable {Context : Type} (bits : BitEncoding Context)
  (arity : Program Context ℕ bits natBitEncoding)

private abbrev Positive := {x : Context // 0 < arity.run x}

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k : ℕ}
  (F : ExactFieldPresentation)

local notation "P" => F.toMatrixValuePresentation d
local notation "K" => SymPlGH.Statement.Presentation.K (F.toMatrixValuePresentation d)
local notation "E" => ScalarLedger G k
local notation "Cell" => scalarLedgerBits G k
local notation "Out" => SymPlGH.Statement.FieldLedgerValue (P) k
local notation "OutBits" => (P).fieldLedgerValueBits k

end SymPlGH.Record
