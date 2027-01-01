module

public import SymPlGH.Problem.Record.RecordCappedPostorder
public import SymPlGH.Statement.ScalarLedgerBitBounds
public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Encoding.FinListUniformSize
public import SymPlGH.Problem.ProbeCoordinateProgram

/-!
# Exact evaluation of the addressed ledger tape

One printed instruction describes a local row calculation and its
child addresses. The tape stores one entry at each address, so a
shared child can be read repeatedly from the same entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped BigOperators Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {Kind : Type} {k w b : ℕ}
variable (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Tag" => Fin (b+1)
local notation "Cell" => Tag × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) L
local notation "Tape" => List Cell
local notation "TapeBits" => listBitEncoding CellBits
local notation "Operands" => Fin w → ℕ
local notation "OperandBits" => finitePiBitEncoding (fun _ : Fin w => natBitEncoding)
local notation "Instruction" => Kind × Operands
local notation "InstructionBits" => prodBitEncoding kindBits OperandBits
local notation "SourceBits" => listBitEncoding InstructionBits
local notation "Partial" => Tape × Instruction
local notation "PartialBits" => prodBitEncoding TapeBits InstructionBits
local notation "Arguments" => Kind × (Fin w → Cell)
local notation "ArgumentBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin w => CellBits))

abbrev blankLedgerCell : Cell := (Fin.last b,1)

def addressedLedgerArguments : Program Partial Arguments PartialBits ArgumentBits := by
  let old := projectFirst TapeBits InstructionBits
  let node := projectSecond TapeBits InstructionBits
  let addresses := (projectSecond kindBits OperandBits).comp node
  let lookup (i : Fin w) := (selectFramedListGetD CellBits blankLedgerCell).comp
    (((finitePiGet (fun _ : Fin w => natBitEncoding) i).comp addresses).fanout old)
  exact ((projectFirst kindBits OperandBits).comp node).fanout (tableFixedPrograms PartialBits CellBits lookup)

/-- The polynomial-time program sending `(tape,node)` to `tape ++ [localRead.run (node.1,fun i =>
    tape[node.2 i]?.getD blankLedgerCell)]`. -/
def addressedLedgerStep (localRead : Program Arguments Cell ArgumentBits CellBits) :
    Program Partial Tape PartialBits TapeBits :=
  let row := (singletonFramedList CellBits).comp (localRead.comp (addressedLedgerArguments kindBits))
  (appendFramedList CellBits).comp ((projectFirst TapeBits InstructionBits).fanout row)

variable (localRead : Program (Kind × (Fin w → Fin (b+1) × ScalarLedger G k)) (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin w =>
    prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

def rowBitConstant (C : ℕ) : ℕ :=
  2 * finBitEncodingUniformBound (b+1) + 1 +
    (2 * (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding _).size t) + 1) +
      2 * (k * (Nat.size (C+2) + 2) + 1)

/-- The address tape is append-only. Pay for its quadratic bit cap
from the actual printed instruction word. -/
def addressedLedgerTapeProgram (C : ℕ) : Program (List Instruction) Tape SourceBits TapeBits :=
  cappedRecordStackProgram InstructionBits CellBits (addressedLedgerStep kindBits localRead)
    (2 * (rowBitConstant (G := G) (k := k) (b := b) C + 2)) 2

/-- The zero row has no character coefficient. -/
def ledgerRootConstant (root : Fin b → Option E) : Tag → Option E :=
  Fin.lastCases none root

/-- Multiply the selected character's fixed coefficient by the cell's ledger. -/
def ledgerRootProgram (root : Fin b → Option E) : Program Cell (Option E) CellBits (optionBitEncoding L) := by
  let tagBits := finBitEncoding (b+1)
  let output := optionBitEncoding L
  let coefficient := (ofFiniteDomain tagBits output (ledgerRootConstant root)).comp (projectFirst tagBits L)
  let operand := (optionGetD L 1).comp coefficient
  let product := multiplyLedgerProgram.comp (operand.fanout (projectSecond tagBits L))
  let present := (optionSome L).comp product
  exact (selectByBool output).comp
    (((optionIsSome L).comp coefficient).fanout (present.fanout (constant CellBits output none)))

/-- Running `ledgerRootProgram` on `cell` returns `(ledgerRootConstant root cell.1).map (fun c => c
    * cell.2)`. -/
@[simp] theorem ledgerRootProgram_run (root : Fin b → Option E) (cell : Cell) :
    (ledgerRootProgram root).run cell = (ledgerRootConstant root cell.1).map (fun c => c * cell.2) := by
  simp only [ledgerRootProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    ofFiniteDomain_run,optionGetD_run,multiplyLedgerProgram_run,optionSome_run,selectByBool_run,
    optionIsSome_run,constant_run]
  cases ledgerRootConstant root cell.1 <;> rfl

local notation "RootInput" => List Instruction × ℕ
local notation "RootBits" => prodBitEncoding SourceBits natBitEncoding

end SymPlGH.Record
