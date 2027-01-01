module

public import SymPlGH.Problem.Counting.CountingCircuitFieldsSerializer
public import SymPlGH.Problem.Counting.CountingWholeTableauPostfixAssembler
public import SymPlGH.Problem.Counting.CountingBooleanPostfixSize
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.TM2.Composition

/-!
# Official circuit word from supplied postfix streams

The stream packet supplies the initial, transition and final Boolean
formula tokens. The physical assembler concatenates them, and the
threaded postfix machine emits actual numeric gate rows. One false
seed gate is inserted exactly as in the semantic circuit compiler.
The token frames pay for the public unary gate count; the public unary
input count is an explicit input resource.

The stream packet is an input to this program.
-/

@[expose] public section

namespace SymPlGH.Problem.PostfixCircuitWordProgram

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CountingPostfixCircuitWordProgram.N := natBitEncoding
open CountingPostfixCircuitWordProgram
noncomputable abbrev CountingPostfixCircuitWordProgram.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingPostfixCircuitWordProgram.T := prodBitEncoding N N
abbrev CountingPostfixCircuitWordProgram.L := listBitEncoding T
abbrev CountingPostfixCircuitWordProgram.R := listBitEncoding L
abbrev CountingPostfixCircuitWordProgram.Rows := listBitEncoding (listBitEncoding N)
abbrev CountingPostfixCircuitWordProgram.Stack := listBitEncoding N
abbrev CountingPostfixCircuitWordProgram.StateBits :=
  prodBitEncoding (prodBitEncoding N Stack) Rows
abbrev CountingPostfixCircuitWordProgram.PacketBits :=
  prodBitEncoding (prodBitEncoding L R) L
noncomputable abbrev CountingPostfixCircuitWordProgram.InputBits :=
  prodBitEncoding U PacketBits

/-- Complete standard-TM2 program from an input-paid unary circuit
arity and the three supplied postfix stream families to the exact
official circuit word in its bitized alphabet encoding. -/
noncomputable def word :
    Program (ℕ × WholeTableauPostfixAssembler.Packet)
      (List Alphabet) InputBits alphabetWordBitEncoding := by
  let packet := projectSecond U PacketBits
  let inputCount := projectFirst U PacketBits
  let tokens := WholeTableauPostfixAssembler.program.comp packet
  let seed := constant InputBits StateBits
    ((1, []), [[0, 0, 0]])
  let state := BooleanExpression.PostfixStepProgram.run.comp
    (seed.fanout tokens)
  let header := (projectFirst (prodBitEncoding N Stack)
    Rows).comp state
  let stack := (projectSecond N Stack).comp header
  let rows := (projectSecond
    (prodBitEncoding N Stack) Rows).comp state
  let zero := constant InputBits N 0
  let outputGate := (selectFramedListGetD N 0).comp
    (zero.fanout stack)
  let tokenCountUnary := (framedListLengthUnary T).comp tokens
  let gateCountUnary := PublicUnaryCount.FramedToPublic.toPublic.comp
    (addUnary.comp
      ((constant InputBits unaryNatBitEncoding 1).fanout
        tokenCountUnary))
  exact CircuitFieldsSerializer.word.comp
    (inputCount.fanout
      (gateCountUnary.fanout (outputGate.fanout rows)))

/-- The circuit word program writes the official circuit word from the supplied postfix streams. -/
@[simp] theorem word_run
    (inputCount : ℕ)
    (packet : WholeTableauPostfixAssembler.Packet) :
    let tokens := WholeTableauPostfixAssembler.program.run packet
    let state := BooleanExpression.PostfixStepProgram.run.run
      (((1, []), [[0, 0, 0]]), tokens)
    word.run (inputCount, packet) =
      CircuitFieldsDeserializer.circuitFieldsWord
        (inputCount,
          (1 + tokens.length,
            (state.1.2[0]?.getD 0, state.2))) := by
  rfl

/-- When the supplied physical streams are exactly those of a typed
Boolean expression, the machine prints its standalone circuit word. -/
theorem word_of_expression
    {inputs : ℕ}
    (expr : BooleanExpression inputs)
    (packet : WholeTableauPostfixAssembler.Packet)
    (hpacket : WholeTableauPostfixAssembler.program.run packet =
      expr.postfixTokens) :
    word.run (inputs, packet) =
      (BooleanExpression.closedCircuit expr).2.encode := by
  rw [word_run, hpacket,
    BooleanExpression.PostfixStepProgram.run_expression]
  simp only [BooleanExpression.postfix_length]
  rw [← CircuitFieldsDeserializer.circuitFieldsWord_typed
    (BooleanExpression.closedCircuit expr).2]
  simp [BooleanExpression.closedCircuit_gateCount,
    BooleanExpression.closedCircuit_output_val,
    BooleanExpression.closedCircuit_rawGateRows]

end SymPlGH.Problem.PostfixCircuitWordProgram
