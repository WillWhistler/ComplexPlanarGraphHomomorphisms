module

public import SymPlGH.Problem.Counting.CountingRawCircuitCNFProgram
public import SymPlGH.Problem.Counting.CountingExactThreeRawCNFExactifyMachine

/-!
# Physical circuit-to-exact-three-CNF writer on structured input

The checked numeric Tseitin table writer feeds the checked clause
exactification program. The variable count remains an explicit unary
input, paid for by its own physical word. This module supplies both a
bitized writer and a literal Γ′ output TM2 theorem.

Parsing the canonical circuit word and forming the unary count from
its two unary width fields remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem.RawCircuitExactCNFWordProgram

open scoped Classical
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Statement

abbrev CountingRawCircuitExactCNFWordProgram.NatPair := prodBitEncoding natBitEncoding natBitEncoding
open CountingRawCircuitExactCNFWordProgram
abbrev CountingRawCircuitExactCNFWordProgram.NatList := listBitEncoding natBitEncoding
abbrev CountingRawCircuitExactCNFWordProgram.Rows := listBitEncoding NatList
abbrev CircuitBits := prodBitEncoding NatPair Rows
noncomputable abbrev CountedCircuitBits :=
  prodBitEncoding ThreeCNF.bitizedUnaryCountEncoding CircuitBits

/-- Physical exact-three-CNF public-word writer with a supplied unary
variable count. -/
noncomputable def word :
    Program (ℕ × ((ℕ × ℕ) × List (List ℕ)))
      (List Alphabet) CountedCircuitBits
        SymPlGH.Bridge.alphabetWordBitEncoding :=
  ThreeCNF.rawExactCNFFieldsProgram.comp
    ((Program.identity ThreeCNF.bitizedUnaryCountEncoding).parallel
      RawCircuitCNFProgram.clauses)

/-- The exact-three CNF word program writes the word of the circuit's exact-three CNF. -/
@[simp] theorem word_run
    (variableCount inputCount outputGate : ℕ)
    (gateRows : List (List ℕ)) :
    word.run (variableCount,
      ((inputCount, outputGate), gateRows)) =
      ThreeCNF.rawExactCNFWord variableCount
        (RawCircuitCNFProgram.clauses.run
          ((inputCount, outputGate), gateRows)) := by
  change ThreeCNF.rawExactCNFFieldsProgram.run
    (variableCount, RawCircuitCNFProgram.clauses.run
      ((inputCount, outputGate), gateRows)) = _
  rw [ThreeCNF.rawExactCNFFieldsProgram_run]

/-- On typed circuits, the output is exactly the public word of the
parsimonious exact-three-CNF construction. -/
theorem word_eq_toExactThreeCNF_encode
    {inputCount gates : ℕ}
    (circuit : SequentialBooleanCircuit inputCount gates) :
    word.run (inputCount + gates,
      ((inputCount, circuit.output.val),
        circuit.rawGateRows)) =
      circuit.toThreeCNF.exactify.encode := by
  rw [word_run, RawCircuitCNFProgram.clauses_typed_circuit]
  exact circuit.rawCircuitExactCNFWord_eq_toExactThreeCNF_encode

end SymPlGH.Problem.RawCircuitExactCNFWordProgram
