module

public import SymPlGH.Problem.ReaderForestRecord
public import Mathlib.Data.List.Forall2

/-!
# Local reads on the printed forest chart

Every displayed slot is read in the original stencil at its own
postorder position. The tag and finite choice list suffice to check
this property before evaluating any entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Local Leaf Unary Binary : Type} {slots d : ℕ}

/-- The tag and finite alternatives of one postorder stencil. -/
def FixedRecordInstruction.stencilChoices : FixedRecordInstruction Local Leaf Unary Binary →
    RecordStencilTag Leaf Unary Binary × List Local
  | .inl (tag, choices) => (.inl tag, choices)
  | .inr (.inl (tag, choices)) => (.inr (.inl tag), choices)
  | .inr (.inr (tag, choices)) => (.inr (.inr tag), choices)

variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))

/-- A displayed slot has a value for every declared choice of its stencil. -/
def ReaderStencil.Readable (stencil : ReaderStencil Local Leaf Unary Binary) : Prop :=
  ∀ j : Fin stencil.2.length, ∃ slot : Fin slots, slot.val = j.val ∧
    ∀ choice ∈ stencil.1.stencilChoices.2, ∃ colour, decode stencil.1.stencilChoices.1 choice slot = some colour

variable (initial : Leaf) (multiply : Binary) (unitChoice productChoice : Local)
variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

local notation "Compiler" => readerForestRecordProgram initial multiply unitChoice productChoice
  localBits leafBits unaryBits binaryBits d

end SymPlGH.Record
