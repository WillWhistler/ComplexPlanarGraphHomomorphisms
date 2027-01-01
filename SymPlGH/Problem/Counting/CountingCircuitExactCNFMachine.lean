module

public import SymPlGH.Problem.Counting.CountingCircuitFieldsDeserializer
public import SymPlGH.Problem.Counting.CountingRawCircuitExactCNFWordProgram

/-!
# Public circuit-word to exact-three-CNF machine

The canonical source word is parsed physically. Its two public unary
widths pay for both the binary input offset and the unary variable
count. The parsed rows feed the physical Tseitin and exactification
writers. The resulting machine has polynomial time in the complete
official source word, including both unary widths.
-/

@[expose] public section

namespace SymPlGH.Problem.CircuitExactCNFMachine

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev CountingCircuitExactCNFMachine.U := ThreeCNF.bitizedUnaryCountEncoding
open CountingCircuitExactCNFMachine
abbrev CountingCircuitExactCNFMachine.N := natBitEncoding
abbrev CountingCircuitExactCNFMachine.Rows := listBitEncoding (listBitEncoding N)
noncomputable abbrev ParsedBits :=
  prodBitEncoding U (prodBitEncoding U (prodBitEncoding N Rows))

noncomputable def getInputUnary :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits U :=
  projectFirst U (prodBitEncoding U (prodBitEncoding N Rows))

noncomputable def getTail :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (ℕ × (ℕ × List (List ℕ)))
      ParsedBits (prodBitEncoding U (prodBitEncoding N Rows)) :=
  projectSecond U (prodBitEncoding U (prodBitEncoding N Rows))

noncomputable def getGateUnary :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits U :=
  (projectFirst U (prodBitEncoding N Rows)).comp getTail

noncomputable def getOutputRows :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (ℕ × List (List ℕ))
      ParsedBits (prodBitEncoding N Rows) :=
  (projectSecond U (prodBitEncoding N Rows)).comp getTail

noncomputable def getOutput :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits N :=
  (projectFirst N Rows).comp getOutputRows

noncomputable def getRows :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (List (List ℕ)) ParsedBits Rows :=
  (projectSecond N Rows).comp getOutputRows

noncomputable def CountingCircuitExactCNFMachine.variableCount :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ)))) ℕ
      ParsedBits U :=
  PublicUnaryCount.addPublicUnary.comp
    (getInputUnary.fanout getGateUnary)

noncomputable def circuitTable :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      ((ℕ × ℕ) × List (List ℕ))
      ParsedBits
      (prodBitEncoding (prodBitEncoding N N) Rows) :=
  ((PublicUnaryCount.toBinary.comp getInputUnary).fanout
    getOutput).fanout getRows

/-- Physically route parsed public circuit fields to the structured
exact-three-CNF writer. -/
noncomputable def writerInput :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (ℕ × ((ℕ × ℕ) × List (List ℕ)))
      ParsedBits
      (prodBitEncoding U
        (prodBitEncoding (prodBitEncoding N N) Rows)) :=
  variableCount.fanout circuitTable

/-- The writer input program assembles the writer input. -/
@[simp] theorem writerInput_run
    (inputCount gateCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    writerInput.run
      (inputCount, (gateCount, (outputGate, gateRows))) =
      (inputCount + gateCount,
        ((inputCount, outputGate), gateRows)) := by
  simp [writerInput, variableCount, circuitTable,
    getInputUnary, getGateUnary, getTail,
    getOutput, getOutputRows, getRows]

/-- Checked bitized writer from the complete official numeric circuit
word to the exact-three-CNF public word. -/
noncomputable def word :
    Program (ℕ × (ℕ × (ℕ × List (List ℕ))))
      (List Alphabet)
      CircuitFieldsDeserializer.circuitFieldsBitized
      alphabetWordBitEncoding :=
  RawCircuitExactCNFWordProgram.word.comp
    (writerInput.comp CircuitFieldsDeserializer.parse)

/-- Exact output on any well-typed sequential Boolean circuit. -/
theorem word_typed_circuit
    {inputCount gates : ℕ}
    (circuit : SequentialBooleanCircuit inputCount gates) :
    word.run (inputCount,
      (gates, (circuit.output.val, circuit.rawGateRows))) =
      circuit.toThreeCNF.exactify.encode := by
  change RawCircuitExactCNFWordProgram.word.run
    (writerInput.run
      (CircuitFieldsDeserializer.parse.run
        (inputCount,
          (gates, (circuit.output.val, circuit.rawGateRows))))) = _
  rw [CircuitFieldsDeserializer.parse_run,
    writerInput_run,
    RawCircuitExactCNFWordProgram.word_eq_toExactThreeCNF_encode]

end SymPlGH.Problem.CircuitExactCNFMachine
