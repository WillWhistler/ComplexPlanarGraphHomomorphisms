module

public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.TM2.TaggedSkipFalseProgram
public import SymPlGH.Complexity.TM2.WordHead
public import SymPlGH.Complexity.TM2.WordStructural

/-!
# Two-way source-paid sum routing

The left and right source packets have different types and each
branch program is defined only on its own packet. A finite tag rewrite
places the right packet in a one-sided lazy router, then places the
remaining left packet in a second lazy router. Neither branch is
invoked on an input of the other type.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH
open SymPlGH.Complexity

noncomputable def wordHeadProgram :
    Program (List Bool) Bool bitstringEncoding boolBitEncoding where
  run := TM2WordHead.headDFalse
  outputSize := TM2WordHead.head_polynomialOutputSize
  polytime := TM2WordHead.head_polytime

noncomputable def wordTailProgram :
    Program (List Bool) (List Bool)
      bitstringEncoding bitstringEncoding where
  run := List.tail
  outputSize := TM2WordStructural.tail_polynomialOutputSize
  polytime := TM2WordStructural.tail_polytime

/-- Reframe `first ⊕ second` as
`second ⊕ (first ⊕ result)`. The extra result case has no preimage;
the machine only reads and writes the leading tag bits. -/
noncomputable def rerouteSumTag
    {First Second Result : Type}
    (first : BitEncoding First)
    (second : BitEncoding Second)
    (result : BitEncoding Result) :
    Program (First ⊕ Second) (Second ⊕ (First ⊕ Result))
      (sumBitEncoding first second)
      (sumBitEncoding second (sumBitEncoding first result)) := by
  let B := bitstringEncoding
  let rawOutput := sumBitEncoding B (sumBitEncoding B B)
  let onSecond : Program (List Bool)
      (List Bool ⊕ (List Bool ⊕ List Bool)) B rawOutput :=
    (sumInl B (sumBitEncoding B B)).comp wordTailProgram
  let onFirst : Program (List Bool)
      (List Bool ⊕ (List Bool ⊕ List Bool)) B rawOutput :=
    (sumInr B (sumBitEncoding B B)).comp
      ((sumInl B B).comp wordTailProgram)
  let raw := (selectByBool rawOutput).comp
    (wordHeadProgram.fanout (onSecond.fanout onFirst))
  let function : First ⊕ Second → Second ⊕ (First ⊕ Result)
    | .inl value => .inr (.inl value)
    | .inr value => .inl value
  have houtput : ∀ packet,
      rawOutput.encode
        (raw.run ((sumBitEncoding first second).encode packet)) =
      (sumBitEncoding second (sumBitEncoding first result)).encode
        (function packet) := by
    intro packet
    cases packet <;> rfl
  exact {
    run := function
    outputSize := PolynomialOutputSize.transport_encoding
      (sumBitEncoding first second).encode function
      (by intro input; rfl) houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      (sumBitEncoding first second).encode function
      (by intro input; rfl) houtput raw.polytime }

/-- Standard-TM2 case analysis for two separately costed source
programs with the same result encoding. -/
noncomputable def twoWaySumProgram
    {First Second Result : Type}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    {resultEncoding : BitEncoding Result}
    (first : Program First Result firstEncoding resultEncoding)
    (second : Program Second Result secondEncoding resultEncoding) :
    Program (First ⊕ Second) Result
      (sumBitEncoding firstEncoding secondEncoding)
      resultEncoding := by
  let secondPacket : Program Second (First ⊕ Result)
      secondEncoding (sumBitEncoding firstEncoding resultEncoding) :=
    (sumInr firstEncoding resultEncoding).comp second
  let secondRouter :=
    SymPlGH.Complexity.TM2TaggedSkipFalse.program
      secondEncoding (sumBitEncoding firstEncoding resultEncoding)
      secondPacket
  let firstRouter :=
    SymPlGH.Complexity.TM2TaggedSkipFalse.program
      firstEncoding resultEncoding first
  exact firstRouter.comp
    (secondRouter.comp
      (rerouteSumTag firstEncoding secondEncoding resultEncoding))

/-- On a left input, the two-way program runs the first program. -/
@[simp] theorem twoWaySumProgram_run_inl
    {First Second Result : Type}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    {resultEncoding : BitEncoding Result}
    (first : Program First Result firstEncoding resultEncoding)
    (second : Program Second Result secondEncoding resultEncoding)
    (input : First) :
    (twoWaySumProgram first second).run (.inl input) =
      first.run input := rfl

/-- On a right input, the two-way program runs the second program. -/
@[simp] theorem twoWaySumProgram_run_inr
    {First Second Result : Type}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    {resultEncoding : BitEncoding Result}
    (first : Program First Result firstEncoding resultEncoding)
    (second : Program Second Result secondEncoding resultEncoding)
    (input : Second) :
    (twoWaySumProgram first second).run (.inr input) =
      second.run input := rfl

end SymPlGH.Complexity.Structured
