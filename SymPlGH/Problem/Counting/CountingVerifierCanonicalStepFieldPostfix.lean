module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalStepCascadePostfix
public import SymPlGH.Problem.Counting.CountingTM2CanonicalCellWireProgram

/-!
# Physical canonical next-row bit printers by field

Each fixed machine label has a checked symbolic statement printer.
The source-and-slot label cascade selects its output formula or the
stationary halted-row fallback. Fixed label/state fields use fixed
canonical input wires; a cell field uses source-paid slot arithmetic.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalStepFieldPostfix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2BoundaryStepCircuit
open SymPlGH.Problem.TM2SymbolicMachineStep
open SymPlGH.Problem.TM2SymbolicReindex
open SymPlGH.Problem.VerifierCanonicalSymbolicPrinter
open SymPlGH.Problem.VerifierCanonicalStepStatementPrinter
open SymPlGH.Problem.VerifierCanonicalStepCascadePostfix
open SymPlGH.Problem.BooleanExpression

abbrev N_countingVerifierCanonicalStepFieldPostfix := natBitEncoding
abbrev T_countingVerifierCanonicalStepFieldPostfix := prodBitEncoding N_countingVerifierCanonicalStepFieldPostfix N_countingVerifierCanonicalStepFieldPostfix
abbrev L_countingVerifierCanonicalStepFieldPostfix := listBitEncoding T_countingVerifierCanonicalStepFieldPostfix
abbrev B_countingVerifierCanonicalStepFieldPostfix := bitstringEncoding
abbrev I_countingVerifierCanonicalStepFieldPostfix := prodBitEncoding B_countingVerifierCanonicalStepFieldPostfix N_countingVerifierCanonicalStepFieldPostfix

/-- Physical next-step formula stream for one fixed label bit. -/
noncomputable def labelProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : Option problem.verifierMachine.tm.Λ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I_countingVerifierCanonicalStepFieldPostfix L_countingVerifierCanonicalStepFieldPostfix :=
  VerifierCanonicalStepCascadePostfix.program problem palette
    (fun label =>
      (statementPrinter problem palette label).label value)
    (VerifierCanonicalSymbolicPrinter.initialLabel
      problem palette value)

/-- The label program writes the postfix tokens of the next-row label bit. -/
theorem labelProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : Option problem.verifierMachine.tm.Λ)
    (source : List Bool) (slot : ℕ) :
    (labelProgram problem palette value).run (source, slot) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inl value)).postfixTokens := by
  apply VerifierCanonicalStepCascadePostfix.program_totalStep
  · intro label
    have h := (statementPrinter problem palette label).label_ok
      value source slot
    rw [statementPrinter_symbolic] at h
    simpa [mapSymbolic, liftBit] using h
  · rfl

/-- Physical next-step formula stream for one fixed internal-state
bit. -/
noncomputable def stateProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : problem.verifierMachine.tm.σ) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I_countingVerifierCanonicalStepFieldPostfix L_countingVerifierCanonicalStepFieldPostfix :=
  VerifierCanonicalStepCascadePostfix.program problem palette
    (fun label =>
      (statementPrinter problem palette label).state value)
    (VerifierCanonicalSymbolicPrinter.initialState
      problem palette value)

/-- The state program writes the postfix tokens of the next-row state bit. -/
theorem stateProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (value : problem.verifierMachine.tm.σ)
    (source : List Bool) (slot : ℕ) :
    (stateProgram problem palette value).run (source, slot) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inl value))).postfixTokens := by
  apply VerifierCanonicalStepCascadePostfix.program_totalStep
  · intro label
    have h := (statementPrinter problem palette label).state_ok
      value source slot
    rw [statementPrinter_symbolic] at h
    simpa [mapSymbolic, liftBit] using h
  · rfl

/-- Halted-row fallback for a source-and-slot canonical cell bit. -/
noncomputable def cellFallback
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I_countingVerifierCanonicalStepFieldPostfix L_countingVerifierCanonicalStepFieldPostfix :=
  (TM2CanonicalCellWireProgram.inputToken
    problem.verifierMachine.tm palette cell).comp
      (projectSecond B_countingVerifierCanonicalStepFieldPostfix N_countingVerifierCanonicalStepFieldPostfix)

/-- Physical next-step formula stream for one fixed cell category and
source-paid binary stack slot. -/
noncomputable def cellProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I_countingVerifierCanonicalStepFieldPostfix L_countingVerifierCanonicalStepFieldPostfix :=
  VerifierCanonicalStepCascadePostfix.program problem palette
    (fun label =>
      (statementPrinter problem palette label).cell cell)
    (cellFallback problem palette cell)

/-- The cell program writes the tokens of a step field. -/
theorem cellProgram_tokens
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (cell : CellKind problem.verifierMachine.tm)
    (source : List Bool)
    (slot : Fin
      (problem.verifierStackPolynomial.eval source.length)) :
    (cellProgram problem palette cell).run
        (source, slot.val) =
      (VerifierCanonicalTransitionSemantics.stepBit
        problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  apply VerifierCanonicalStepCascadePostfix.program_totalStep
  · intro label
    let workingSlot : Fin
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)) :=
      ⟨slot.val, lt_of_lt_of_le slot.isLt
        (width_le_workingCapacity _ _)⟩
    have h := (statementPrinter problem palette label).cell_ok
      cell source workingSlot
    rw [statementPrinter_symbolic] at h
    simpa [workingSlot, mapSymbolic, liftBit] using h
  · exact TM2CanonicalCellWireProgram.inputToken_eq_postfix
      problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)
      slot cell

end SymPlGH.Problem.VerifierCanonicalStepFieldPostfix
