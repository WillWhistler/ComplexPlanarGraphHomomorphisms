module

public import SymPlGH.Problem.StencilPathCompletion

/-!
# Reading the local controls of a stencil path

The declared arity of a stencil determines its active slots.
The chart contains exactly those physical slots. A complete
chart assignment fixes their colours, leaving any padded
slots outside the read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH

variable {Tag : Type} {slots d : ℕ}

/-- The local controls of a stencil: a value in `Fin d` for each slot. -/
abbrev StencilLocal (slots d : ℕ) := Fin slots → Fin d

/-- The bit encoding of `StencilLocal slots d`. -/
def stencilLocalBits (slots d : ℕ) : BitEncoding (StencilLocal slots d) :=
  finitePiBitEncoding (fun _ => finBitEncoding d)

/-- All local controls, as a list. -/
def stencilLocalChoices (slots d : ℕ) : List (StencilLocal slots d) :=
  (Finset.univ : Finset (StencilLocal slots d)).toList

/-- Slot labels at a unary stencil. The initial node has no
chart slots. -/
def stencilPathDecode (count : Tag → ℕ) : RecordStencilTag Unit Tag Unit →
    StencilLocal slots d → Fin slots → Option (Fin d)
  | .inr (.inl tag), values, slot => if slot.val < count tag then some (values slot) else none
  | _, _, _ => none

variable (rows : List (AddressedFaceStencil Tag)) (chart : List CornerAddress)

variable (seed choices : List (StencilLocal slots d)) (count : Tag → ℕ)
variable (allowedCount : ∀ tag, count tag ≤ slots)
variable (localCount : ∀ i : Fin rows.length, rows[i].2.length = count rows[i].1)

local notation "Tree" => stencilPathTree seed choices rows
local notation "Decode" => stencilPathDecode count
local notation "Word" => fun values => List.map
  (fun chosen => (Sum.inr (Sum.inl chosen) : StencilPathInstruction (StencilLocal slots d) Tag))
  (stencilPathChoices rows values)

variable {K : Type} [Field K] {width : ℕ}
variable (tables : FixedRecordTables K (StencilLocal slots d) Unit Tag Unit width)

end SymPlGH.Record
