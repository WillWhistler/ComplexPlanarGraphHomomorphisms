module

public import SymPlGH.Problem.Native.NativeOwnerPlacedColumn
public import SymPlGH.Problem.BlackLeaf.BlackLeafOwnerSlotCheck
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# Install the owner of a grouped retiring black leaf

The paid grouping has one old host factor and one transported
old tip factor. Both use the selected host column and the same
physical occurrence catalogue. A fresh owner names their product
at the original dart and its new signed word address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.UnitEquation

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
  (kinds : Fin cols → Kind) (ports : Fin 2 ↪ Fin w)

abbrev N_blackLeafGroupedOwner := natBitEncoding
abbrev Pair_blackLeafGroupedOwner := prodBitEncoding N_blackLeafGroupedOwner N_blackLeafGroupedOwner
abbrev BlackLeafGroupedOwner.Names := listBitEncoding N_blackLeafGroupedOwner
open BlackLeafGroupedOwner
abbrev BlackLeafGroupedOwner.Scope := prodBitEncoding Names Names
abbrev BlackLeafGroupedOwner.Slot := blackLeafRecordSlotBits
abbrev BlackLeafGroupedOwner.Directory := listBitEncoding Slot

local notation "Row" => Fin cols → OwnerColumnInstruction Kind a w cols
local notation "Columns" => ownerColumnBits cols
local notation "RowBits" => finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)
local notation "Rows" => listBitEncoding RowBits
local notation "State" => blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits

/-- The owner row of a grouped black leaf. -/
def blackLeafGroupedOwnerRow (host tip : ℕ) (column : Fin cols) : OwnerColumnInstruction Kind a w cols :=
  ((kinds column,fun _ => 0), fun port =>
    if port = ports 0 then some (host,column) else if port = ports 1 then some (tip,column) else none)

/-- The program writing the owner row. -/
def blackLeafGroupedOwnerRowProgram : Program (ℕ × ℕ) Row Pair_blackLeafGroupedOwner RowBits := by
  let cell (column : Fin cols) : Program (ℕ × ℕ) (OwnerColumnInstruction Kind a w cols)
      Pair_blackLeafGroupedOwner (ownerColumnInstructionBits kindBits a w cols) :=
    let atHost := (optionSome Columns).comp
      ((projectFirst N_blackLeafGroupedOwner N_blackLeafGroupedOwner).fanout (constant Pair_blackLeafGroupedOwner (finBitEncoding cols) column))
    let atTip := (optionSome Columns).comp
      ((projectSecond N_blackLeafGroupedOwner N_blackLeafGroupedOwner).fanout (constant Pair_blackLeafGroupedOwner (finBitEncoding cols) column))
    let child (i : Fin w) := if i = ports 0 then atHost else if i = ports 1 then atTip
      else constant Pair_blackLeafGroupedOwner (optionBitEncoding Columns) none
    (constant Pair_blackLeafGroupedOwner (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => N_blackLeafGroupedOwner)))
      (kinds column,fun _ => 0)).fanout (tableFixedPrograms Pair_blackLeafGroupedOwner (optionBitEncoding Columns) child)
  exact tableFixedPrograms Pair_blackLeafGroupedOwner (ownerColumnInstructionBits kindBits a w cols) cell

/-- The input of the grouped owner. -/
abbrev BlackLeafGroupedOwnerInput (Kind : Type) (a w cols : ℕ) :=
  BlackLeafOwnerQuery Kind a w cols × ((ℕ × ℕ) × NativeNormScope)

/-- The bit encoding of `BlackLeafGroupedOwnerInput Kind a w cols`. -/
abbrev blackLeafGroupedOwnerInputBits : BitEncoding (BlackLeafGroupedOwnerInput Kind a w cols) :=
  prodBitEncoding (blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits) (prodBitEncoding Pair_blackLeafGroupedOwner Scope)

/-- The old owner rows stay in place. The owner at the emitted tip
is a new row using the two paid old factors. -/
def blackLeafGroupedOwnerProgram :
    Program (BlackLeafGroupedOwnerInput Kind a w cols) (BlackLeafOwnerQuery Kind a w cols)
      (blackLeafGroupedOwnerInputBits kindBits) (blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols)
          kindBits) := by
  let query := projectFirst (blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits) (prodBitEncoding Pair_blackLeafGroupedOwner
      Scope)
  let cut := projectSecond (blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits) (prodBitEncoding Pair_blackLeafGroupedOwner
      Scope)
  let state := (projectFirst State blackLeafNumberedTipBits).comp query
  let retired := (projectSecond State blackLeafNumberedTipBits).comp query
  let rows := (projectFirst Rows Directory).comp state
  let directory := (projectSecond Rows Directory).comp state
  let old := (projectFirst Pair_blackLeafGroupedOwner Scope).comp cut
  let scope := (projectSecond Pair_blackLeafGroupedOwner Scope).comp cut
  let row := (blackLeafGroupedOwnerRowProgram (a := a) kindBits kinds ports).comp old
  let extended := (appendFramedList RowBits).comp (rows.fanout ((singletonFramedList RowBits).comp row))
  let fresh := (lengthFramedList RowBits).comp rows
  let dart := (projectFirst N_blackLeafGroupedOwner groupedWordStateBits).comp retired
  let root := ((projectSecond addressedWordBits N_blackLeafGroupedOwner).comp (projectSecond N_blackLeafGroupedOwner groupedWordStateBits)).comp retired
  let slot := root.fanout (fresh.fanout scope)
  let updated := (setFramedList Slot).comp ((dart.fanout slot).fanout directory)
  exact (extended.fanout updated).fanout retired

section Read

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d b k : ℕ}

local notation "E" => ScalarLedger G k
local notation "Cell" => Fin (b+1) × E
local notation "Blank" => (Fin.last b, (1 : E))
local notation "Tag" => Kind × (Fin a → Fin d)
local notation "LabelBits" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d))
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)

variable (read : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w => prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k)))
  (C : ℕ) (fallback : Fin d)

end Read
end SymPlGH.Record
