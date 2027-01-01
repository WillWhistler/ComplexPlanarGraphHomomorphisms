module

public import SymPlGH.Problem.Counting.CountingTM2SymbolicStatementSize

/-!
# Fixed-machine gate bound for one public tableau transition

Every initial working-buffer coordinate is one public input wire or a
Boolean constant. A fixed statement therefore has a constant output
formula-size bound. Taking the maximum over the machine's finite label
set gives a single constant for all output bits and public widths.
Combined with the linear public row-bit count, this gives a linear
budget for the separate per-bit circuits at one transition.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2MachineStepSize

open scoped Classical
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2WorkingBufferInput
open SymPlGH.Problem.TM2SymbolicConfiguration
open SymPlGH.Problem.TM2SymbolicMachineStep
open SymPlGH.Problem.TM2SymbolicStatementSize
open SymPlGH.Problem.TM2SymbolicSizePrimitives
open SymPlGH.Problem.TM2BoundaryStepCircuit
open SymPlGH.Problem.BooleanExpression

/-- A machine-dependent constant upper-bounding every one-step
output formula, independent of row width. -/
noncomputable def machineFormulaBound
    (tm : Turing.FinTM2) : ℕ := by
  letI : Fintype tm.Λ := tm.ΛFin
  exact (Finset.univ : Finset tm.Λ).sup
    (fun label => stmtBound tm (tm.m label) 1)

end SymPlGH.Problem.TM2MachineStepSize
