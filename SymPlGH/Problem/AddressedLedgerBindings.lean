module

public import SymPlGH.Problem.AddressedLedgerTape
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Assign the local labels on the original ledger tape

A node retains the original variable addresses for its local
stencil. Reading an assignment changes those operands into their
labels. The child addresses and the node order stay in place.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {Kind : Type} {d a w : ℕ} (kindBits : BitEncoding Kind)

/-- A ledger binding: a kind with its local labels and a word of labels. -/
abbrev LedgerBinding (Kind : Type) (a w : ℕ) := (Kind × (Fin a → ℕ)) × (Fin w → ℕ)
/-- The bit encoding of `LedgerBinding Kind a w`. -/
abbrev ledgerBindingBits (w a : ℕ) {Kind : Type} (kindBits : BitEncoding Kind) :
    BitEncoding (LedgerBinding Kind a w) :=
  prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => natBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin w => natBitEncoding))

local notation "Assignment" => List (Fin d)
local notation "AssignmentBits" => listBitEncoding (finBitEncoding d)
local notation "Labels" => finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)
local notation "ScheduleBits" => finitePiBitEncoding (fun _ : Fin a => natBitEncoding)
local notation "ChildBits" => finitePiBitEncoding (fun _ : Fin w => natBitEncoding)
local notation "Binding" => LedgerBinding Kind a w
local notation "BindingBits" => ledgerBindingBits w a kindBits
local notation "ReadKindBits" => prodBitEncoding kindBits Labels
local notation "Instruction" => (Kind × (Fin a → Fin d)) × (Fin w → ℕ)
local notation "InstructionBits" => prodBitEncoding ReadKindBits ChildBits

def resolveLedgerOperandsProgram {Label : Type} (encoding : BitEncoding Label) (fallback : Label) :
    Program (List Label × Binding) ((Kind × (Fin a → Label)) × (Fin w → ℕ))
      (prodBitEncoding (listBitEncoding encoding) BindingBits)
      (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => encoding))) ChildBits) := by
  let values := listBitEncoding encoding
  let bound := projectSecond values BindingBits
  let header := (projectFirst (prodBitEncoding kindBits ScheduleBits) ChildBits).comp bound
  let kind := (projectFirst kindBits ScheduleBits).comp header
  let schedule := (projectSecond kindBits ScheduleBits).comp header
  let child := (projectSecond (prodBitEncoding kindBits ScheduleBits) ChildBits).comp bound
  let assignment := projectFirst values BindingBits
  let read (i : Fin a) := (selectFramedListGetD encoding fallback).comp
    (((finitePiGet (fun _ : Fin a => natBitEncoding) i).comp schedule).fanout assignment)
  let labels := tableFixedPrograms (prodBitEncoding values BindingBits) encoding read
  exact (kind.fanout labels).fanout child

/-- Resolve the operand label at each named slot, retaining the
child addresses. The label table may itself contain names. -/
def resolveLedgerTapeProgram {Label : Type} (encoding : BitEncoding Label) (fallback : Label) :
    Program (List Label × List Binding) (List ((Kind × (Fin a → Label)) × (Fin w → ℕ)))
      (prodBitEncoding (listBitEncoding encoding) (listBitEncoding BindingBits))
      (listBitEncoding
        (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => encoding))) ChildBits)) :=
  retainedWordRow (resolveLedgerOperandsProgram kindBits encoding fallback)

/-- Apply the assignment by reading each original local variable
word once at its node. -/
def assignLedgerTapeProgram (fallback : Fin d) : Program (Assignment × List Binding) (List Instruction)
    (prodBitEncoding AssignmentBits (listBitEncoding BindingBits)) (listBitEncoding InstructionBits) :=
  resolveLedgerTapeProgram kindBits (finBitEncoding d) fallback

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k b : ℕ} {Context : Type}
variable (bits : BitEncoding Context)

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) L
local notation "LiteralTape" => List Binding × ℕ
local notation "LiteralBits" => prodBitEncoding (listBitEncoding BindingBits) natBitEncoding

variable (localRead : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))

end SymPlGH.Record
