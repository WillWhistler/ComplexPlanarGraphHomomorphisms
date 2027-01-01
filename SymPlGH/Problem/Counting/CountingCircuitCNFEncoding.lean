module

public import SymPlGH.Problem.Counting.CountingCircuitCNF
public import SymPlGH.Statement.EncodingSize

/-!
# Public bit-size envelope for the parsimonious circuit CNF

The semantic Tseitin clauses have at most three literals each and a
linear number of clauses. The nested statement encodings therefore
have a polynomial word-length bound in the circuit's input and gate
counts. A standard TM2 writer and the arbitrary verifier-to-circuit
compiler remain separate tasks.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement

namespace CircuitLiteral

variable {inputs gates : ℕ}

/-- Input-variable numbers precede auxiliary-gate numbers. -/
def number (literal : CircuitLiteral inputs gates) : ℕ :=
  (finSumFinEquiv literal.wire : Fin (inputs + gates)).val

/-- A literal uses one numeric variable and one sign bit. -/
def encode (literal : CircuitLiteral inputs gates) : List Alphabet :=
  encodePair encodeNat encodeBool (literal.number, literal.positive)

end CircuitLiteral

namespace SequentialBooleanCircuit

variable {inputs gates : ℕ}

end SequentialBooleanCircuit

end SymPlGH.Problem
