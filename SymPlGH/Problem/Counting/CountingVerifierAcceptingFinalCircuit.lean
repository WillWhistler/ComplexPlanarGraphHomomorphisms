module

public import SymPlGH.Problem.Counting.CountingTM2TargetRowCircuit

/-!
# Exact accepting-final-row circuit for the public counting verifier

The circuit reads the canonical final verifier row and accepts exactly
the witnesses accepted by the verifier's official Boolean output.
The target-row checker handles an unreachable accepting halt row by
returning false, so no extra reachability hypothesis is required. Its
gate count is paid by the source-length row polynomial.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2TargetRowCircuit

/-- The gate bound of the accepting final-row circuit. -/
noncomputable def CountingProblem.verifierFinalGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  Polynomial.C 2 +
    Polynomial.C 3 * problem.verifierBitPolynomial

/-- The final gate polynomial at a length is `2 + 3` times the verifier bit polynomial at that
    length. -/
@[simp]
theorem CountingProblem.verifierFinalGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierFinalGatePolynomial.eval length =
      2 + 3 * problem.verifierBitPolynomial.eval length := by
  simp [CountingProblem.verifierFinalGatePolynomial]

end SymPlGH.Statement
