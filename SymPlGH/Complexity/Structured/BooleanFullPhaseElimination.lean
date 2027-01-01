module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimPrefixBound
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Automatically budgeted physical full-phase elimination

The public input is only a physically framed Boolean matrix with an
aligned phase-tag list. A standard TM2 prints the explicit unary
quadratic state-size budget from the actual input encoding; another
machine supplies one iteration marker per physical matrix row; and
the guarded threaded fold performs all elimination steps. The
all-input cost theorem is unconditional. For square, aligned inputs,
the proved prefix bound ensures no guard reset occurs, so the result
equals the ordinary full-phase elimination fold.

This returns a residual table and supplied block tags. Connecting
those tags and the terminal residual table to the original quadratic
phase sum is a separate algebraic invariant; this module does not
claim a complete Gauss-sum evaluator.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Full-phase elimination of a table, run for a step budget linear in its size. -/
noncomputable def booleanFullPhaseElimination
    (table : BooleanFullPhaseBranchInput) :
    BooleanFullPhaseElimState :=
  booleanFullPhaseCappedElimination
    (128 *
      (booleanFullPhaseBranchInputEncoding.size table + 1) ^ 2,
      table)

/-- Standard TM2 with a source-paid unary cap and exactly one fuel
marker per physically framed input matrix row. -/
noncomputable def booleanFullPhaseEliminationProgram :
    Program BooleanFullPhaseBranchInput
      BooleanFullPhaseElimState
      booleanFullPhaseBranchInputEncoding
      booleanFullPhaseElimStateEncoding := by
  let T := booleanFullPhaseBranchInputEncoding
  let budget : Program _ _ T unaryNatBitEncoding :=
    physicalMonomialBudget T 128 2
  exact (booleanFullPhaseCappedEliminationProgram.comp
    (budget.fanout (Program.identity T))).transport
      booleanFullPhaseElimination
      (fun table => by
        change booleanFullPhaseCappedElimination
          ((physicalMonomialBudget T 128 2).run table,
            table) = booleanFullPhaseElimination table
        rw [physicalMonomialBudget_run]
        rfl)

/-- The program computes the full elimination of the table. -/
@[simp] theorem booleanFullPhaseEliminationProgram_run
    (table : BooleanFullPhaseBranchInput) :
    booleanFullPhaseEliminationProgram.run table =
      booleanFullPhaseElimination table := rfl

/-- The generated physical budget never cuts off an ordinary
elimination prefix when the public table is square and phase aligned. -/
theorem booleanFullPhaseElimination_eq_fold
    (table : BooleanFullPhaseBranchInput)
    (hwell : BooleanFullPhaseTable.WellFormed table) :
    booleanFullPhaseElimination table =
      foldWords booleanFullPhaseElimClient.run
        (booleanFullPhaseElimInitial table,
          List.range table.1.length) := by
  unfold booleanFullPhaseElimination
  apply booleanFullPhaseCappedElimination_eq_fold
  intro consumed remaining _
  exact booleanFullPhaseElimPrefix_size_le
    table hwell consumed

end SymPlGH.Complexity.Structured
