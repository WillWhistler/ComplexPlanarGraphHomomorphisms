module

public import SymPlGH.Problem.ReaderForestSlotRead
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Fixed menus for the local reader stencil word

Each node of the input provides its coupon tag and the names of its
reader slots. A finite table supplies its choices. The reader decoder
covers the entire ordered slot word for every such choice.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Local Leaf Unary Binary : Type} {slots d : ℕ}

/-- The fixed choices and actual slot counts of the coupon tags. -/
structure ReaderStencilMenu
    (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d)) where
  choices : RecordStencilTag Leaf Unary Binary → List Local
  slotCount : RecordStencilTag Leaf Unary Binary → ℕ
  widthBound : ∀ tag, slotCount tag ≤ slots
  reads : ∀ tag choice, choice ∈ choices tag → ∀ slot : Fin slots, slot.val < slotCount tag →
    ∃ colour, decode tag choice slot = some colour

variable {decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d)}
variable (menu : ReaderStencilMenu decode)

/-- Decode a tag without changing its place or arity in postorder. -/
def ReaderStencilMenu.instruction : RecordStencilTag Leaf Unary Binary → FixedRecordInstruction Local Leaf Unary Binary
  | tag@(.inl leaf) => .inl (leaf, menu.choices tag)
  | tag@(.inr (.inl unary)) => .inr (.inl (unary, menu.choices tag))
  | tag@(.inr (.inr binary)) => .inr (.inr (binary, menu.choices tag))

/-- Each menu instruction carries its tag and choices. -/
@[simp] theorem ReaderStencilMenu.stencilChoices_instruction (tag : RecordStencilTag Leaf Unary Binary) :
    (menu.instruction tag).stencilChoices = (tag, menu.choices tag) := by
  rcases tag with leaf | unary | binary <;> rfl

variable [DecidableEq Leaf] [DecidableEq Unary] [DecidableEq Binary]
variable [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Tag" => RecordStencilTag Leaf Unary Binary
local notation "TagBits" => sumBitEncoding leafBits (sumBitEncoding unaryBits binaryBits)
local notation "I" => fixedRecordInstructionBits localBits leafBits unaryBits binaryBits
local notation "NameBits" => listBitEncoding natBitEncoding

omit [DecidableEq Leaf] [DecidableEq Unary] [DecidableEq Binary]
  [Fintype Leaf] [Fintype Unary] [Fintype Binary] in
/-- Checking just the size of the numbered row pays the full
per-choice readability premise for its assigned instruction. -/
theorem ReaderStencilMenu.readable (tag : RecordStencilTag Leaf Unary Binary) (names : List ℕ)
    (slotsExact : names.length = menu.slotCount tag) :
    ReaderStencil.Readable decode (menu.instruction tag, names) := by
  intro slot
  let index : Fin slots := ⟨slot.val, slot.isLt.trans_le (slotsExact.le.trans (menu.widthBound tag))⟩
  refine ⟨index, rfl, ?_⟩
  simp only [ReaderStencilMenu.stencilChoices_instruction]
  intro choice allowed
  exact menu.reads tag choice allowed index (slot.isLt.trans_le slotsExact.le)

end SymPlGH.Record
