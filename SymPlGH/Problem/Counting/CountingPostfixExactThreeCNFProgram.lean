module

public import SymPlGH.Problem.Counting.CountingPostfixCircuitWordProgram
public import SymPlGH.Problem.Counting.CountingCircuitExactCNFMachine

/-!
# Exact three-CNF from supplied verifier-formula streams

The postfix circuit writer and the checked public circuit-to-CNF
transducer have literally matching intermediate public bytes. Their
composition is a single polynomial-time program. The stream packet
and public-unary input count remain explicit input resources.
-/

@[expose] public section

namespace SymPlGH.Problem.PostfixExactThreeCNFProgram

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CountingPostfixExactThreeCNFProgram.N := natBitEncoding
open CountingPostfixExactThreeCNFProgram
noncomputable abbrev CountingPostfixExactThreeCNFProgram.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingPostfixExactThreeCNFProgram.T := prodBitEncoding N N
abbrev CountingPostfixExactThreeCNFProgram.L := listBitEncoding T
abbrev CountingPostfixExactThreeCNFProgram.R := listBitEncoding L
abbrev CountingPostfixExactThreeCNFProgram.PacketBits :=
  prodBitEncoding (prodBitEncoding L R) L
noncomputable abbrev CountingPostfixExactThreeCNFProgram.InputBits :=
  prodBitEncoding U PacketBits

/-- Numeric circuit fields produced by the supplied postfix packet. -/
noncomputable def fields (input :
    ℕ × WholeTableauPostfixAssembler.Packet) :
    ℕ × (ℕ × (ℕ × List (List ℕ))) :=
  let tokens := WholeTableauPostfixAssembler.program.run input.2
  let state := BooleanExpression.PostfixStepProgram.run.run
    (((1, []), [[0, 0, 0]]), tokens)
  (input.1,
    (1 + tokens.length,
      (state.1.2[0]?.getD 0, state.2)))

/-- The same physical circuit-word machine, interpreted with the
official circuit-field bit encoding expected by the CNF transducer. -/
noncomputable def fieldsProgram :
    Program (ℕ × WholeTableauPostfixAssembler.Packet)
      (ℕ × (ℕ × (ℕ × List (List ℕ))))
      InputBits
      CircuitFieldsDeserializer.circuitFieldsBitized where
  run := fields
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := fields)
      (raw := PostfixCircuitWordProgram.word.outputSize)
    · intro input; rfl
    · rintro ⟨inputCount, packet⟩
      rw [PostfixCircuitWordProgram.word_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := fields)
      (raw := PostfixCircuitWordProgram.word.polytime)
    · intro input; rfl
    · rintro ⟨inputCount, packet⟩
      rw [PostfixCircuitWordProgram.word_run]
      rfl

/-- The fields program computes the exact three-CNF fields. -/
@[simp] theorem fieldsProgram_run
    (input : ℕ × WholeTableauPostfixAssembler.Packet) :
    fieldsProgram.run input = fields input := rfl

/-- Costed physical composition with the exact-width CNF machine. -/
noncomputable def word :
    Program (ℕ × WholeTableauPostfixAssembler.Packet)
      (List Alphabet) InputBits alphabetWordBitEncoding :=
  CircuitExactCNFMachine.word.comp fieldsProgram

/-- Exact parsimonious CNF word whenever the supplied stream packet
comes from one typed Boolean expression. -/
theorem word_of_expression
    {inputs : ℕ}
    (expr : BooleanExpression inputs)
    (packet : WholeTableauPostfixAssembler.Packet)
    (hpacket : WholeTableauPostfixAssembler.program.run packet =
      expr.postfixTokens) :
    word.run (inputs, packet) =
      (BooleanExpression.closedCircuit expr).2.toThreeCNF.exactify.encode := by
  let circuit := BooleanExpression.closedCircuit expr
  have hfields : fields (inputs, packet) =
      (inputs,
        (circuit.1,
          (circuit.2.output.val, circuit.2.rawGateRows))) := by
    apply CircuitFieldsDeserializer.circuitFieldsWord_injective
    calc
      CircuitFieldsDeserializer.circuitFieldsWord
          (fields (inputs, packet)) =
        PostfixCircuitWordProgram.word.run
          (inputs, packet) := by
            exact (PostfixCircuitWordProgram.word_run
              inputs packet).symm
      _ = circuit.2.encode :=
        PostfixCircuitWordProgram.word_of_expression
          expr packet hpacket
      _ = CircuitFieldsDeserializer.circuitFieldsWord
          (inputs,
            (circuit.1,
              (circuit.2.output.val, circuit.2.rawGateRows))) := by
        exact (CircuitFieldsDeserializer.circuitFieldsWord_typed
          circuit.2).symm
  change CircuitExactCNFMachine.word.run
    (fieldsProgram.run (inputs, packet)) = _
  rw [fieldsProgram_run, hfields]
  exact CircuitExactCNFMachine.word_typed_circuit circuit.2

end SymPlGH.Problem.PostfixExactThreeCNFProgram
