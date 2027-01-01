module

public import SymPlGH.Problem.Counting.CountingTM2TransitionRelationCircuit

/-!
# Public verifier transition relation

The one-circuit local row checker is specialized to the actual public
`CountingProblem` verifier. Its input consists of two rows, each with
`verifierBitPolynomial.eval |x|` bits. Its gate count is bounded by a
source-length polynomial derived from the physical stack-width bound.
For a fixed witness and time index, the next canonical row satisfies
the circuit and is the unique legal bounded row that does so.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2TransitionRelationCircuit

/-- Source-length polynomial paying for all gates in one complete
adjacent-row relation circuit. -/
noncomputable def CountingProblem.verifierTransitionGatePolynomial
    (problem : CountingProblem) : Polynomial ℕ :=
  let tm := problem.verifierMachine.tm
  Polynomial.C 2 +
    Polynomial.C (bitFormulaBound tm + 1) *
      (Polynomial.C (bitBase tm) +
        problem.verifierStackPolynomial *
          Polynomial.C (bitPerCell tm))

/-- The transition gate polynomial at a length is `2 + (f + 1) * (base + s * perCell)`, with `f`
    the bit formula bound and `s` the verifier stack polynomial at that length. -/
@[simp]
theorem CountingProblem.verifierTransitionGatePolynomial_eval
    (problem : CountingProblem) (length : ℕ) :
    problem.verifierTransitionGatePolynomial.eval length =
      2 +
        (bitFormulaBound problem.verifierMachine.tm + 1) *
          (bitBase problem.verifierMachine.tm +
            problem.verifierStackPolynomial.eval length *
              bitPerCell problem.verifierMachine.tm) := by
  simp [CountingProblem.verifierTransitionGatePolynomial]

end SymPlGH.Statement
