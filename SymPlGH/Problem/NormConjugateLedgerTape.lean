module

public import SymPlGH.Problem.NormLedgerFamily

/-!
# Reflect an addressed norm operand in its scalar ledger

The reflected operand keeps every child address and label slot.
Its local read conjugates the input cells back, reads the original
instruction, and conjugates the output in the same fixed group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted
open scoped Classical BigOperators

variable {Kind : Type} {a w d b k : ℕ} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  (kindBits : BitEncoding Kind)

local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "Cell" => Fin (b+1) × E
local notation "CellBits" => prodBitEncoding (finBitEncoding (b+1)) L
local notation "Labels" => Fin a → Fin d
local notation "LabelsBits" => finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)
local notation "Tag" => Kind × Labels
local notation "TagBits" => prodBitEncoding kindBits LabelsBits
local notation "MarkedKind" => Bool × Kind
local notation "MarkedTag" => MarkedKind × Labels
local notation "MarkedKindBits" => prodBitEncoding boolBitEncoding kindBits
local notation "MarkedTagBits" => prodBitEncoding MarkedKindBits LabelsBits
local notation "Children" => Fin w → Cell
local notation "ChildrenBits" => finitePiBitEncoding (fun _ : Fin w => CellBits)
local notation "Args" => Tag × Children
local notation "ArgsBits" => prodBitEncoding TagBits ChildrenBits
local notation "MarkedArgs" => MarkedTag × Children
local notation "MarkedArgsBits" => prodBitEncoding MarkedTagBits ChildrenBits
local notation "Binding" => LedgerBinding Kind a w
local notation "MarkedBinding" => LedgerBinding MarkedKind a w
local notation "BindingBits" => ledgerBindingBits w a kindBits
local notation "MarkedBindingBits" => ledgerBindingBits w a MarkedKindBits

/-- Conjugation leaves the cell's support tag unchanged. -/
def mapNormCell {b : ℕ} (f : E →* E) (cell : Fin (b+1) × E) : Fin (b+1) × E :=
  (cell.1,f cell.2)

def mapNormCellProgram {b : ℕ} (f : E →* E) :
    Program (Fin (b+1) × E) (Fin (b+1) × E)
      (prodBitEncoding (finBitEncoding (b+1)) L) (prodBitEncoding (finBitEncoding (b+1)) L) :=
  (projectFirst (finBitEncoding (b+1)) L).fanout
    ((ledgerHomProgram f).comp (projectSecond (finBitEncoding (b+1)) L))

@[simp] theorem mapNormCellProgram_run {b : ℕ} (f : E →* E) (x : Fin (b+1) × E) :
    (mapNormCellProgram f).run x = mapNormCell f x := by
  simp only [mapNormCellProgram, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, ledgerHomProgram_run, mapNormCell]

variable (read : Program ((Kind × (Fin a → Fin d)) × (Fin w → Fin (b+1) × ScalarLedger G k))
  (Fin (b+1) × ScalarLedger G k)
  (prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => finBitEncoding d)))
    (finitePiBitEncoding (fun _ : Fin w =>
      prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))))
  (prodBitEncoding (finBitEncoding (b+1)) (scalarLedgerBits G k))) (mirror : ScalarLedger G k ≃* ScalarLedger G k)

/-- The original dispatcher is shared by both copies. The mirror
bit applies the exact field-conjugate ledger action to this row. -/
def reflectedNormLocalProgram : Program MarkedArgs Cell MarkedArgsBits CellBits := by
  let tag := projectFirst MarkedTagBits ChildrenBits
  let marked := (projectFirst MarkedKindBits LabelsBits).comp tag
  let kind := (projectSecond boolBitEncoding kindBits).comp marked
  let labels := (projectSecond MarkedKindBits LabelsBits).comp tag
  let children := projectSecond MarkedTagBits ChildrenBits
  let original := read.comp ((kind.fanout labels).fanout children)
  let restore := tableFixedPrograms MarkedArgsBits CellBits fun i =>
    (mapNormCellProgram mirror.symm.toMonoidHom).comp ((finitePiGet (fun _ : Fin w => CellBits) i).comp children)
  let reflected := (mapNormCellProgram mirror.toMonoidHom).comp (read.comp ((kind.fanout labels).fanout restore))
  exact (selectByBool CellBits).comp (((projectFirst boolBitEncoding kindBits).comp marked).fanout
    (reflected.fanout original))

/-- The reflected local program conjugates the read of a mirrored cell. -/
@[simp] theorem reflectedNormLocalProgram_run (flag : Bool) (tag : Tag) (children : Children) :
    (reflectedNormLocalProgram kindBits read mirror).run (((flag,tag.1),tag.2),children) =
      if flag then mapNormCell mirror.toMonoidHom
        (read.run (tag,fun i => mapNormCell mirror.symm.toMonoidHom (children i)))
      else read.run (tag,children) := by
  have restored :
      (tableFixedPrograms MarkedArgsBits CellBits fun i =>
        (mapNormCellProgram mirror.symm.toMonoidHom).comp
          ((finitePiGet (fun _ : Fin w => CellBits) i).comp
            (projectSecond MarkedTagBits ChildrenBits))).run (((flag,tag.1),tag.2),children) =
        (fun i => mapNormCell mirror.symm.toMonoidHom (children i)) := by
    funext i
    simp only [tableFixedPrograms_run, Program.comp_run, mapNormCellProgram_run,
      finitePiGet_run, projectSecond_run]
  simp only [reflectedNormLocalProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, selectByBool_run, restored, mapNormCellProgram_run]

/-- The polynomial-time program sending `rows` to `rows.map (markNormBinding flag)`. -/
def markNormTapeProgram (flag : Bool) : Program (List Binding) (List MarkedBinding)
    (listBitEncoding BindingBits) (listBitEncoding MarkedBindingBits) :=
  let header := prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => natBitEncoding))
  let deps := finitePiBitEncoding (fun _ : Fin w => natBitEncoding)
  let head := projectFirst header deps
  let kind := (projectFirst kindBits (finitePiBitEncoding (fun _ : Fin a => natBitEncoding))).comp head
  let positions := (projectSecond kindBits (finitePiBitEncoding (fun _ : Fin a => natBitEncoding))).comp head
  let marked := (constant BindingBits boolBitEncoding flag).fanout kind
  mapFramedList ((marked.fanout positions).fanout (projectSecond header deps))

end SymPlGH.Record
