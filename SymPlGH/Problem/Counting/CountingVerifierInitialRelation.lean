module

public import SymPlGH.Problem.Counting.CountingTM2InitialRelationCircuit

/-!
# Public verifier initial-row relation

The initial-row circuit takes witness bits and one alleged verifier
row. On every legal witness it accepts the canonical row and uniquely
determines that row among supported width-bounded configurations. Its
gate count is bounded by a polynomial in the original source length.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2InitialRelationCircuit

/-- The canonical first row is exactly the Mathlib machine's actual
initial configuration on the paired public input and witness. -/
theorem CountingProblem.verifierBoundedRow_zero
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool) :
    (problem.verifierBoundedRow input witness
      ⟨0, by omega⟩).val =
      Turing.initList problem.verifierMachine.tm
        ((encodeBitPair (input, List.ofFn witness)).map
          problem.verifierMachine.inputAlphabet.invFun) := by
  rfl

/-- The gate bound of the initial-row circuit. -/
noncomputable def CountingProblem.verifierInitialGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  Polynomial.C 2 +
    Polynomial.C 33 * problem.verifierBitPolynomial

/-- The initial gate polynomial at a length is `2 + 33` times the verifier bit polynomial at that
    length. -/
@[simp]
theorem CountingProblem.verifierInitialGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierInitialGatePolynomial.eval length =
      2 + 33 * problem.verifierBitPolynomial.eval length := by
  simp [CountingProblem.verifierInitialGatePolynomial]

end SymPlGH.Statement
