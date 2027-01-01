module

public import SymPlGH.Statement.ScalarLedgerBitBounds
public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# A fixed local ledger stencil on the original child rows

The finite table supplies the output line and its normalization
coefficient. Each original child contributes one field factor,
with its prescribed endomorphism on ledger coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open scoped BigOperators Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k w b : ℕ}

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Tag" => Fin (b+1)
local notation "TagBits" => finBitEncoding (b+1)
local notation "Cell" => Tag × E
local notation "CellBits" => prodBitEncoding TagBits L
local notation "Input" => Fin w → Cell
local notation "InputBits" => finitePiBitEncoding (fun _ : Fin w => CellBits)
local notation "Table" => (Fin w → Tag) → Option (Fin b × E)

/-- Select the fixed local program named by the instruction tag. -/
def localLedgerDispatcher {t : ℕ} (rows : Fin t → Program Input Cell InputBits CellBits) :
    Program (Fin t × Input) Cell (prodBitEncoding (finBitEncoding t) InputBits) CellBits :=
  let tags := finBitEncoding t
  let index := (ofFiniteDomain tags natBitEncoding Fin.val).comp (projectFirst tags InputBits)
  let outputs := (listFixedPrograms InputBits CellBits (List.ofFn rows)).comp (projectSecond tags InputBits)
  (selectFramedListGetD CellBits (Fin.last b,1)).comp (index.fanout outputs)

/-- The dispatcher runs the row of the tag on the children. -/
@[simp] theorem localLedgerDispatcher_run {t : ℕ} (rows : Fin t → Program Input Cell InputBits CellBits)
    (tag : Fin t) (children : Input) : (localLedgerDispatcher rows).run (tag,children) = (rows tag).run children := by
  simp [localLedgerDispatcher,tag.isLt]

end SymPlGH.Record
