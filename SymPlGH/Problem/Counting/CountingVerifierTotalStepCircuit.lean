module

public import SymPlGH.Problem.Counting.CountingTM2TotalStepCircuit

/-!
# Total-step circuits for actual public verifier rows

At every adjacent pair of canonical verifier rows, the compiled
full-machine circuit reads the public Boolean code of the first row
and returns each bit of the second. The row width is the polynomial
given by the actual TM2 time and input bound. The gate
budget per output bit is a fixed constant of the supplied verifier
machine, including its finite label and reachable-symbol tables.
-/

@[expose] public section

namespace SymPlGH.Statement

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2DeterministicTableau
open SymPlGH.Problem.TM2TotalStepCircuit
open SymPlGH.Problem.TM2MachineStepSize

/-- Official canonical verifier rows satisfy the exact physical
totalized-step equation at every adjacent index. -/
theorem CountingProblem.verifierBoundedRow_step
    (problem : CountingProblem) (input : List Bool)
    (witness : Fin (problem.witnessLength.eval input.length) → Bool)
    (index : Fin (problem.verifierTimePolynomial.eval input.length)) :
    (problem.verifierBoundedRow input witness
      ⟨index.val + 1, by omega⟩).val =
      totalStep problem.verifierMachine.tm.step
        (problem.verifierBoundedRow input witness
          ⟨index.val, by omega⟩).val := by
  have hrows := (rows_consistent
    problem.verifierMachine.tm.step
    (problem.verifierInitialConfiguration input witness)
    (problem.verifierTimePolynomial.eval input.length)).2 index
  simpa [CountingProblem.verifierBoundedRow,
    CountingProblem.verifierRows] using hrows

end SymPlGH.Statement
