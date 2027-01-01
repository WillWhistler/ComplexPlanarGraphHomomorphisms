module

public import SymPlGH.Problem.Record.RecordPostorderSemantics
public import SymPlGH.Complexity.Structured.SumTwoWay
public import SymPlGH.Complexity.Structured.Finite

/-!
# Dispatch on the fixed record stencil tags

A token separates into a finite stencil tag and its independently framed
choice list. Tag tests select one of a fixed finite family of programs on
the retained payload.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

section Dispatch

variable {Tag Input Output : Type} [Fintype Tag]
variable (tagBits : BitEncoding Tag) (inputBits : BitEncoding Input) (outputBits : BitEncoding Output)
variable (cases : Tag → Program Input Output inputBits outputBits)
variable (fallback : Program Input Output inputBits outputBits)

def dispatchTags [DecidableEq Tag] : List Tag →
    Program (Tag × Input) Output (prodBitEncoding tagBits inputBits) outputBits
  | [] => fallback.comp (projectSecond tagBits inputBits)
  | tag :: rest =>
      let isSelected := (ofFiniteDomain tagBits boolBitEncoding (fun q => decide (q = tag))).comp
        (projectFirst tagBits inputBits)
      let selected := (cases tag).comp (projectSecond tagBits inputBits)
      (selectByBool outputBits).comp
        (isSelected.fanout (selected.fanout (dispatchTags rest)))

private theorem dispatchTags_run [DecidableEq Tag] (tags : List Tag) (tag : Tag) (input : Input)
    (member : tag ∈ tags) :
    (dispatchTags tagBits inputBits outputBits cases fallback tags).run (tag, input) =
      (cases tag).run input := by
  induction tags with
  | nil => simp at member
  | cons first rest ih =>
      by_cases same : tag = first
      · simp [dispatchTags, same]
      · simp [dispatchTags, same, ih ((List.mem_cons.mp member).resolve_left same)]

/-- All alternatives are fixed when the program is constructed. -/
def dispatchFiniteTagProgram :
    Program (Tag × Input) Output (prodBitEncoding tagBits inputBits) outputBits := by
  classical
  exact dispatchTags tagBits inputBits outputBits cases fallback (Finset.univ : Finset Tag).toList

/-- The dispatch program runs the case program of the tag. -/
@[simp] theorem dispatchFiniteTagProgram_run (tag : Tag) (input : Input) :
    (dispatchFiniteTagProgram tagBits inputBits outputBits cases fallback).run (tag, input) =
      (cases tag).run input := by
  classical
  unfold dispatchFiniteTagProgram
  exact dispatchTags_run _ _ _ _ _ _ _ _ (by simp)

end Dispatch

/-- The record stencil tags: leaf, unary and binary tags. -/
abbrev RecordStencilTag (Leaf Unary Binary : Type) := Leaf ⊕ (Unary ⊕ Binary)

variable {Local Leaf Unary Binary : Type}

/-- The bit encoding of `RecordStencilTag Leaf Unary Binary`. -/
abbrev recordStencilTagBits (leafBits : BitEncoding Leaf)
    (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary) :
    BitEncoding (RecordStencilTag Leaf Unary Binary) :=
  sumBitEncoding leafBits (sumBitEncoding unaryBits binaryBits)

/-- The stencil tag and choice list of a record instruction. -/
def splitRecordInstruction : FixedRecordInstruction Local Leaf Unary Binary →
    RecordStencilTag Leaf Unary Binary × List Local
  | .inl (tag, choices) => (.inl tag, choices)
  | .inr (.inl (tag, choices)) => (.inr (.inl tag), choices)
  | .inr (.inr (tag, choices)) => (.inr (.inr tag), choices)

variable (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)

/-- Route the arity tag without inspecting or recompiling the local choice list. -/
def splitRecordInstructionProgram :
    Program (FixedRecordInstruction Local Leaf Unary Binary) (RecordStencilTag Leaf Unary Binary × List Local)
      (fixedRecordInstructionBits localBits leafBits unaryBits binaryBits)
      (prodBitEncoding (recordStencilTagBits leafBits unaryBits binaryBits) (listBitEncoding localBits)) := by
  let choices := Program.identity (listBitEncoding localBits)
  let tail := sumBitEncoding unaryBits binaryBits
  let leaf := (sumInl leafBits tail).parallel choices
  let unary := ((sumInr leafBits tail).comp (sumInl unaryBits binaryBits)).parallel choices
  let binary := ((sumInr leafBits tail).comp (sumInr unaryBits binaryBits)).parallel choices
  exact twoWaySumProgram leaf (twoWaySumProgram unary binary)

/-- The split program computes the split of a record instruction. -/
@[simp] theorem splitRecordInstructionProgram_run (token : FixedRecordInstruction Local Leaf Unary Binary) :
    (splitRecordInstructionProgram localBits leafBits unaryBits binaryBits).run token =
      splitRecordInstruction token := by
  rcases token with ⟨tag, choices⟩ | ⟨tag, choices⟩ | ⟨tag, choices⟩ <;> rfl

end SymPlGH.Record
