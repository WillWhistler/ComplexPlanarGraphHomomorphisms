module

public import SymPlGH.Problem.AddressedLedgerBindings
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Address the columns of the ordered owner hierarchy

Each owner occurrence has one bounded bundle of column instructions.
The child handles name earlier owners and their selected columns.
Local labels retain their original physical occurrence slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- A semantic owner occurrence and one column in its fixed block menu. -/
abbrev OwnerColumn (cols : ℕ) := ℕ × Fin cols

/-- The bit encoding of `OwnerColumn cols`. -/
abbrev ownerColumnBits (cols : ℕ) : BitEncoding (OwnerColumn cols) :=
  prodBitEncoding natBitEncoding (finBitEncoding cols)

/-- A row of the owner hierarchy records the local function, its
label slots and its actual predecessor columns in child order. -/
abbrev OwnerColumnInstruction (Kind : Type) (a w cols : ℕ) :=
  (Kind × (Fin a → ℕ)) × (Fin w → Option (OwnerColumn cols))

/-- The bit encoding of `OwnerColumnInstruction Kind a w cols`. -/
abbrev ownerColumnInstructionBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (OwnerColumnInstruction Kind a w cols) :=
  prodBitEncoding (prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => natBitEncoding)))
    (finitePiBitEncoding (fun _ : Fin w => optionBitEncoding (ownerColumnBits cols)))

/-- A roster of owner columns. -/
abbrev OwnerColumnRoster (Kind : Type) (a w cols : ℕ) :=
  List (Fin cols → OwnerColumnInstruction Kind a w cols) × OwnerColumn cols

/-- The bit encoding of `OwnerColumnRoster Kind a w cols`. -/
abbrev ownerColumnRosterBits {Kind : Type} (kindBits : BitEncoding Kind) (a w cols : ℕ) :
    BitEncoding (OwnerColumnRoster Kind a w cols) :=
  prodBitEncoding
    (listBitEncoding (finitePiBitEncoding (fun _ : Fin cols => ownerColumnInstructionBits kindBits a w cols)))
    (ownerColumnBits cols)

/-- The offset is in the printed hierarchy, where a shared old
word handle may occur with different semantic name bindings. -/
def ownerColumnAddress {cols : ℕ} (p : OwnerColumn cols) : ℕ :=
  p.1 * cols + p.2.val

/-- Owner column addresses respect the order of columns. -/
theorem ownerColumnAddress_lt_iff {cols : ℕ} (x y : OwnerColumn cols) :
    ownerColumnAddress x < ownerColumnAddress y ↔
      x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  have base (p : OwnerColumn cols) : ownerColumnAddress p < (p.1+1)*cols := by
    simpa only [ownerColumnAddress,Nat.add_mul,Nat.one_mul,Nat.add_lt_add_iff_left] using p.2.isLt
  have start (p : OwnerColumn cols) : p.1*cols ≤ ownerColumnAddress p := Nat.le_add_right _ _
  have move {p z : OwnerColumn cols} (h : p.1 < z.1) :
      ownerColumnAddress p < ownerColumnAddress z :=
    (base p).trans_le ((Nat.mul_le_mul_right cols h).trans (start z))
  constructor
  · intro h
    rcases lt_trichotomy x.1 y.1 with less | same | greater
    · exact Or.inl less
    · refine Or.inr ⟨same,?_⟩
      change x.2.val < y.2.val
      simpa only [ownerColumnAddress,same,Nat.add_lt_add_iff_left] using h
    · exact False.elim ((Nat.not_lt_of_ge (move greater).le) h)
  · rintro (less | ⟨same,less⟩)
    · exact move less
    · change x.2.val < y.2.val at less
      simpa only [ownerColumnAddress,same,Nat.add_lt_add_iff_left] using less

/-- The polynomial-time program sending `p` to `ownerColumnAddress p`. -/
def ownerColumnAddressProgram (cols : ℕ) :
    Program (OwnerColumn cols) ℕ (ownerColumnBits cols) natBitEncoding := by
  let node := projectFirst natBitEncoding (finBitEncoding cols)
  let col := (ofFiniteDomain (finBitEncoding cols) natBitEncoding Fin.val).comp
    (projectSecond natBitEncoding (finBitEncoding cols))
  let start := multiplication.comp (node.fanout (constant (ownerColumnBits cols) natBitEncoding cols))
  exact add.comp (start.fanout col)

/-- The owner column address program computes the owner column address. -/
@[simp] theorem ownerColumnAddressProgram_run {cols : ℕ} (p : OwnerColumn cols) :
    (ownerColumnAddressProgram cols).run p = ownerColumnAddress p := by
  simp [ownerColumnAddressProgram,ownerColumnAddress,add_run,ofFiniteDomain_run]

variable {Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind)
variable (positive : 0 < cols)

local notation "Naturals" => natBitEncoding
local notation "Head" => prodBitEncoding kindBits (finitePiBitEncoding (fun _ : Fin a => Naturals))
local notation "Deps" => finitePiBitEncoding (fun _ : Fin w => optionBitEncoding (ownerColumnBits cols))
local notation "Instruction" => OwnerColumnInstruction Kind a w cols
local notation "InstructionBits" => ownerColumnInstructionBits kindBits a w cols
local notation "NodeBits" => finitePiBitEncoding (fun _ : Fin cols => InstructionBits)
local notation "Binding" => LedgerBinding Kind a w
local notation "BindingBits" => ledgerBindingBits w a kindBits
local notation "LocalBits" => prodBitEncoding (ownerColumnBits cols) InstructionBits
local notation "RosterBits" => ownerColumnRosterBits kindBits a w cols

def ownerColumnBindingProgram :
    Program (OwnerColumn cols × Instruction) Binding LocalBits BindingBits := by
  let row := projectSecond (ownerColumnBits cols) InstructionBits
  let header := (projectFirst Head Deps).comp row
  let deps := (projectSecond Head Deps).comp row
  let self := (ownerColumnAddressProgram cols).comp (projectFirst (ownerColumnBits cols) InstructionBits)
  let dep (i : Fin w) := (finitePiGet (fun _ : Fin w => optionBitEncoding (ownerColumnBits cols)) i).comp deps
  let read (i : Fin w) := (mapOptionProgram (ownerColumnAddressProgram cols) (0,⟨0,positive⟩)).comp (dep i)
  let address (i : Fin w) := (selectByBool Naturals).comp (((optionIsSome Naturals).comp (read i)).fanout
    (((optionGetD Naturals 0).comp (read i)).fanout self))
  exact header.fanout (tableFixedPrograms LocalBits Naturals address)

def ownerColumnBundleProgram :
    Program (ℕ × (Fin cols → Instruction)) (List Binding)
      (prodBitEncoding Naturals NodeBits) (listBitEncoding BindingBits) := by
  let source := prodBitEncoding Naturals NodeBits
  let node := projectFirst Naturals NodeBits
  let entries := projectSecond Naturals NodeBits
  let write (c : Fin cols) : Program (ℕ × (Fin cols → Instruction)) Binding source BindingBits :=
    (ownerColumnBindingProgram kindBits positive).comp
      ((node.fanout (constant source (finBitEncoding cols) c)).fanout
        ((finitePiGet (fun _ : Fin cols => InstructionBits) c).comp entries))
  exact listFixedPrograms source BindingBits (List.ofFn write)

/-- Serialize the ordered hierarchy without expanding any child
word. The root and every operand use the same address arithmetic. -/
def ownerColumnEntryTapeProgram :
    Program (OwnerColumnRoster Kind a w cols) (List Binding × ℕ)
      RosterBits (prodBitEncoding (listBitEncoding BindingBits) Naturals) := by
  let table := projectFirst (listBitEncoding NodeBits) (ownerColumnBits cols)
  let root := projectSecond (listBitEncoding NodeBits) (ownerColumnBits cols)
  let indexed := (enumerateFramedList NodeBits).comp table
  let rows := (mapFramedList (ownerColumnBundleProgram kindBits positive)).comp indexed
  exact ((flattenFramedList BindingBits).comp rows).fanout ((ownerColumnAddressProgram cols).comp root)

end SymPlGH.Record
