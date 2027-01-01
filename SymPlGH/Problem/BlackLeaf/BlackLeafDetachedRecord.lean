module

public import SymPlGH.Problem.BlackLeaf.BlackLeafDetachedAtCut
public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenSewnOwner

/-!
# Keep the record root issued for the detached black leaf
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.UnitEquation SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

attribute [local irreducible] blackLeafMeasuredBaseFanLedgerProgram blackLeafFrozenStackRuntimeProgram
  blackLeafFrozenSortedStackProgram blackLeafFrozenGraftProgram blackLeafStackRuntimeProgram

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_blackLeafDetachedRecord := natBitEncoding
abbrev Names_blackLeafDetachedRecord := listBitEncoding N_blackLeafDetachedRecord
abbrev BlackLeafDetachedRecord.Scope := prodBitEncoding Names_blackLeafDetachedRecord Names_blackLeafDetachedRecord
open BlackLeafDetachedRecord
abbrev Root_blackLeafDetachedRecord := prodBitEncoding N_blackLeafDetachedRecord Scope
abbrev BlackLeafDetachedRecord.Receipt := blackLeafDetachedOwnerReceiptBits
abbrev BlackLeafDetachedRecord.Slot := blackLeafRecordSlotBits
abbrev BlackLeafDetachedRecord.Directory := listBitEncoding Slot

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)

local notation "Owner" => BlackLeafOwnerQuery Kind a w cols
local notation "OwnerBits" => blackLeafOwnerQueryBits (a := a) (w := w) (cols := cols) kindBits

/-- Read the owner issued at the literal old tip flag. The temporary
bent word address belongs to the norm probe, while the scope and
instruction root belong to the issued record. -/
def blackLeafDetachedRecordRootProgram :
    Program (Owner × BlackLeafDetachedOwnerReceipt) (Option BlackLeafDetachedRecordRoot)
      (prodBitEncoding OwnerBits Receipt) (optionBitEncoding blackLeafDetachedRecordRootBits) := by
  let receipt := projectSecond OwnerBits Receipt
  let state := blackLeafAddressedRecordStateBits (a := a) (w := w) (cols := cols) kindBits
  let rows := listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols))
  let directory := (projectSecond rows Directory).comp
    ((projectFirst state blackLeafNumberedTipBits).comp (projectFirst OwnerBits Receipt))
  let flag := (projectFirst N_blackLeafDetachedRecord boolBitEncoding).comp
    ((projectFirst (prodBitEncoding N_blackLeafDetachedRecord boolBitEncoding) (prodBitEncoding N_blackLeafDetachedRecord (prodBitEncoding N_blackLeafDetachedRecord N_blackLeafDetachedRecord))).comp receipt)
  let slot := (selectOptionalFramedList Slot).comp (flag.fanout directory)
  let getRoot := (projectSecond N_blackLeafDetachedRecord Root_blackLeafDetachedRecord).comp (projectFirst Slot Receipt)
  let keep := (projectSecond Slot Receipt).fanout getRoot
  let retained := (mapOptionWithRetained keep (0,0,[],[])).comp (slot.fanout receipt)
  exact (mapOptionProgram (projectSecond Slot blackLeafDetachedRecordRootBits)
    ((0,0,[],[]),((0,false),0,0,0),0,[],[])).comp retained

end SymPlGH.Record
