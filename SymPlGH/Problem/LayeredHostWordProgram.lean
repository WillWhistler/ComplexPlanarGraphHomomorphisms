module

public import SymPlGH.Problem.LayeredHostProduct
public import SymPlGH.Problem.Record.RecordPostorderSemantics
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.SumTwoWay

/-!
# Emit the word operations of an archived host tree

The stored tree already gives the original product and strip order.
The visit tape carries each strip address and each pure leaf once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Leaf : Type} (leafBits : BitEncoding Leaf) (fallback : Leaf)

abbrev LayeredHostWordProgram.N := natBitEncoding
open LayeredHostWordProgram
private abbrev Choices := listBitEncoding unitBitEncoding
private abbrev Output := sumBitEncoding leafBits N
private abbrev Maybe := optionBitEncoding (Output leafBits)

/-- The bit encoding of `FixedRecordInstruction Unit (Option Leaf) ℕ Unit`. -/
abbrev layeredHostInstructionBits : BitEncoding (FixedRecordInstruction Unit (Option Leaf) ℕ Unit) :=
  fixedRecordInstructionBits unitBitEncoding (optionBitEncoding leafBits) N unitBitEncoding

private def readInstruction :
    Program (FixedRecordInstruction Unit (Option Leaf) ℕ Unit) (Option (Leaf ⊕ ℕ))
      (layeredHostInstructionBits leafBits) (Maybe leafBits) := by
  let pure := (mapOptionProgram (sumInl leafBits N) fallback).comp
    (projectFirst (optionBitEncoding leafBits) Choices)
  let strip := (optionSome (Output leafBits)).comp ((sumInr leafBits N).comp (projectFirst N Choices))
  let product := constant (prodBitEncoding unitBitEncoding Choices) (Maybe leafBits) none
  exact twoWaySumProgram pure (twoWaySumProgram strip product)

end SymPlGH.Record
