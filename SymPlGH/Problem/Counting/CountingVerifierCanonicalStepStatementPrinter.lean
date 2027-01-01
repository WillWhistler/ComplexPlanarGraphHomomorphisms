module

public import SymPlGH.Problem.Counting.CountingTM2SymbolicReindex

/-!
# Physical statement printer for each fixed verifier label

Starting from the canonical public row, the recursive physical
compiler executes one fixed label's TM2 statement. Its symbolic
formula field is exactly the `stepAtLabel` formula with every
old input wire renamed to its canonical coordinate. This equality is
syntactic and holds on arbitrary raw row assignments.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalStepStatementPrinter

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2SymbolicMachineStep
open SymPlGH.Problem.TM2SymbolicConfiguration
open SymPlGH.Problem.TM2SymbolicReindex
open SymPlGH.Problem.VerifierCanonicalSymbolicPrinter

/-- Actual physical symbolic printer for one fixed machine label. -/
noncomputable def statementPrinter
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (label : problem.verifierMachine.tm.Λ) :
    Printer problem palette :=
  (initial problem palette).simulate
    (problem.verifierMachine.tm.m label)
    (label_written_reachable problem.verifierMachine.tm label)

/-- Formula field of the physical printer agrees exactly with the
per-label symbolic interpreter after canonical input reindexing. -/
theorem statementPrinter_symbolic
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (label : problem.verifierMachine.tm.Λ)
    (source : List Bool) :
    (statementPrinter problem palette label).symbolic source =
      mapSymbolic problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.oldToCanonical
          (problem.verifierStackPolynomial.eval source.length))
        (stepAtLabel problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          label) := by
  rw [statementPrinter,
    Printer.simulate_symbolic]
  change
    TM2SymbolicStatement.simulate
      problem.verifierMachine.tm
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))
      (palette.dimension
        (problem.verifierStackPolynomial.eval source.length))
      (workingCapacity_positive _ _)
      (problem.verifierMachine.tm.m label)
      (label_written_reachable problem.verifierMachine.tm label)
      (mapSymbolic problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.oldToCanonical _)
        (fromPublicRow problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
          (workingCapacity problem.verifierMachine.tm
            (problem.verifierStackPolynomial.eval source.length)))) = _
  exact (simulate_map problem.verifierMachine.tm
    (workingCapacity problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))
    (workingCapacity_positive _ _)
    (palette.oldToCanonical _)
    (problem.verifierMachine.tm.m label)
    (label_written_reachable problem.verifierMachine.tm label)
    (fromPublicRow problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)
      (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length)))).symm

end SymPlGH.Problem.VerifierCanonicalStepStatementPrinter
