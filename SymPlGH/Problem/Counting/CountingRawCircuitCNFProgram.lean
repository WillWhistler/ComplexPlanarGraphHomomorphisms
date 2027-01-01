module

public import SymPlGH.Problem.Counting.CountingRawCircuitRowsProgram
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Physical raw CNF table writer for a typed circuit

The indexed gate clauses are followed by one positive unit clause
selecting the output gate. Every component is a structured standard
TM2 program with a polynomial-time witness.
-/

@[expose] public section

namespace SymPlGH.Problem.RawCircuitCNFProgram

open scoped Classical
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev CountingRawCircuitCNFProgram.NatPair := prodBitEncoding natBitEncoding natBitEncoding
open CountingRawCircuitCNFProgram
abbrev CountingRawCircuitCNFProgram.NatList := listBitEncoding natBitEncoding
abbrev CountingRawCircuitCNFProgram.Rows := listBitEncoding NatList
abbrev CountingRawCircuitCNFProgram.Input := prodBitEncoding NatPair Rows
abbrev CountingRawCircuitCNFProgram.Literal := prodBitEncoding natBitEncoding boolBitEncoding
abbrev CountingRawCircuitCNFProgram.Clause := listBitEncoding Literal
abbrev CountingRawCircuitCNFProgram.Clauses := listBitEncoding Clause

noncomputable def CountingRawCircuitCNFProgram.widths :
    Program ((ℕ × ℕ) × List (List ℕ)) (ℕ × ℕ)
      Input NatPair :=
  projectFirst NatPair Rows

noncomputable def CountingRawCircuitCNFProgram.inputs :
    Program ((ℕ × ℕ) × List (List ℕ)) ℕ
      Input natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp widths

noncomputable def CountingRawCircuitCNFProgram.output :
    Program ((ℕ × ℕ) × List (List ℕ)) ℕ
      Input natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp widths

noncomputable def CountingRawCircuitCNFProgram.rows :
    Program ((ℕ × ℕ) × List (List ℕ)) (List (List ℕ))
      Input Rows :=
  projectSecond NatPair Rows

noncomputable def CountingRawCircuitCNFProgram.gateClauses :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List (ℕ × Bool))) Input Clauses :=
  RawCircuitRowsProgram.clauses.comp (inputs.fanout rows)

noncomputable def outputLiteral :
    Program ((ℕ × ℕ) × List (List ℕ)) (ℕ × Bool)
      Input Literal :=
  (add.comp (inputs.fanout output)).fanout
    (constant Input boolBitEncoding true)

noncomputable def outputClauses :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List (ℕ × Bool))) Input Clauses :=
  listFixedPrograms Input Clause
    [listFixedPrograms Input Literal [outputLiteral]]

/-- A concrete polynomial-time standard TM2 writer for the numeric
Tseitin clause table of a typed circuit. -/
noncomputable def clauses :
    Program ((ℕ × ℕ) × List (List ℕ))
      (List (List (ℕ × Bool))) Input Clauses :=
  (appendFramedList Clause).comp
    (gateClauses.fanout outputClauses)

/-- The CNF program writes the clauses of the gate rows and the output. -/
@[simp] theorem clauses_run
    (inputCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    clauses.run ((inputCount, outputGate), gateRows) =
      RawCircuitRowsProgram.clauses.run
        (inputCount, gateRows) ++
        [[(inputCount + outputGate, true)]] := by
  simp [clauses, gateClauses, outputClauses,
    outputLiteral, inputs, output, rows, widths]

/-- Exact numeric Tseitin table equality on a typed circuit. -/
theorem clauses_typed_circuit {inputCount gates : ℕ}
    (circuit : SequentialBooleanCircuit inputCount gates) :
    clauses.run ((inputCount, circuit.output.val),
      circuit.rawGateRows) =
        rawCircuitCNF inputCount circuit.output.val
          circuit.rawGateRows := by
  rw [clauses_run,
    RawCircuitRowsProgram.clauses_typed_circuit]
  rfl

end SymPlGH.Problem.RawCircuitCNFProgram
