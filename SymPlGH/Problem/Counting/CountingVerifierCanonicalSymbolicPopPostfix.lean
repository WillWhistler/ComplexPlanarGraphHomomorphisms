module

public import SymPlGH.Problem.Counting.CountingVerifierCanonicalSymbolicPushPostfix

/-!
# Physical symbolic pop on a source-paid working-buffer cell

The target stack's cell at slot `i` becomes the old cell at `i + 1`.
At the last temporary-buffer slot it becomes the fixed blank bit.
The capacity comparison is physically computed from the public
source-paid width and the verifier's fixed push budget.
-/

@[expose] public section

namespace SymPlGH.Problem.VerifierCanonicalSymbolicPopPostfix

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2CanonicalBitIndex
open SymPlGH.Problem.TM2SymbolicMachineStep
open SymPlGH.Problem.TM2SymbolicPop
open SymPlGH.Problem.SymbolicCellPostfixProgram
open SymPlGH.Problem.BooleanExpression

abbrev N_countingVerifierCanonicalSymbolicPopPostfix := natBitEncoding
abbrev T_countingVerifierCanonicalSymbolicPopPostfix := prodBitEncoding N_countingVerifierCanonicalSymbolicPopPostfix N_countingVerifierCanonicalSymbolicPopPostfix
abbrev L_countingVerifierCanonicalSymbolicPopPostfix := listBitEncoding T_countingVerifierCanonicalSymbolicPopPostfix
abbrev CountingVerifierCanonicalSymbolicPopPostfix.B := bitstringEncoding
open CountingVerifierCanonicalSymbolicPopPostfix
abbrev CountingVerifierCanonicalSymbolicPopPostfix.I := prodBitEncoding B N_countingVerifierCanonicalSymbolicPopPostfix

/-- Binary temporary capacity, evaluated from the literal source
word and the fixed machine-wide push budget. -/
noncomputable def capacityProgram
    (problem : CountingProblem) :
    Program (List Bool × ℕ) ℕ I N_countingVerifierCanonicalSymbolicPopPostfix := by
  let source : Program _ _ I B := projectFirst B N_countingVerifierCanonicalSymbolicPopPostfix
  let width : Program _ _ I N_countingVerifierCanonicalSymbolicPopPostfix :=
    unaryToBinary.comp
      ((VerifierDimensionsProgram.sourcePolynomial
        problem.verifierStackPolynomial).comp source)
  let bonus : Program _ _ I N_countingVerifierCanonicalSymbolicPopPostfix :=
    constant I N_countingVerifierCanonicalSymbolicPopPostfix
      (TM2FiniteAlphabet.machinePushBudget
        problem.verifierMachine.tm + 1)
  exact add.comp (width.fanout bonus)

/-- `capacityProgram` computes `workingCapacity`. -/
@[simp] theorem capacityProgram_run
    (problem : CountingProblem)
    (source : List Bool) (slot : ℕ) :
    (capacityProgram problem).run (source, slot) =
      workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length) := by
  simp [capacityProgram, workingCapacity,
    Nat.add_assoc]

/-- Physical pop update for one fixed cell category. -/
noncomputable def program
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (cell : CellKind problem.verifierMachine.tm)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L_countingVerifierCanonicalSymbolicPopPostfix) :
    Program (List Bool × ℕ) (List (ℕ × ℕ)) I L_countingVerifierCanonicalSymbolicPopPostfix := by
  rcases cell with ⟨k, candidate⟩
  by_cases hk : k = target
  · subst k
    let source : Program _ _ I B := projectFirst B N_countingVerifierCanonicalSymbolicPopPostfix
    let slot : Program _ _ I N_countingVerifierCanonicalSymbolicPopPostfix := projectSecond B N_countingVerifierCanonicalSymbolicPopPostfix
    let next : Program _ _ I N_countingVerifierCanonicalSymbolicPopPostfix := successor.comp slot
    let inside : Program _ _ I boolBitEncoding :=
      lessThan.comp (next.fanout
        (capacityProgram problem))
    let shifted : Program _ _ I L_countingVerifierCanonicalSymbolicPopPostfix :=
      (oldCell ⟨target, candidate⟩).comp
        (source.fanout next)
    let blank : Program _ _ I L_countingVerifierCanonicalSymbolicPopPostfix :=
      constant I L_countingVerifierCanonicalSymbolicPopPostfix (boolToken (decide (none = candidate)))
    exact (selectByBool L_countingVerifierCanonicalSymbolicPopPostfix).comp
      (inside.fanout (shifted.fanout blank))
  · exact oldCell ⟨k, candidate⟩

/-- At the target stack, the pop program reads the old cell at `slot + 1` when that slot is within
    the working capacity, and otherwise the token of whether `candidate` is `none`. -/
@[simp] theorem program_target_run
    (problem : CountingProblem)
    (target : problem.verifierMachine.tm.K)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm target))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L_countingVerifierCanonicalSymbolicPopPostfix)
    (source : List Bool) (slot : ℕ) :
    (program problem target ⟨target, candidate⟩ oldCell).run
        (source, slot) =
      if slot + 1 < workingCapacity
          problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length) then
        (oldCell ⟨target, candidate⟩).run
          (source, slot + 1)
      else boolToken (decide (none = candidate)) := by
  simp [program]

/-- On a stack `k` other than `target`, the pop program runs the old cell program. -/
@[simp] theorem program_other_run
    (problem : CountingProblem)
    (target k : problem.verifierMachine.tm.K)
    (hk : k ≠ target)
    (candidate : Option
      (ReachableStackSymbol problem.verifierMachine.tm k))
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L_countingVerifierCanonicalSymbolicPopPostfix)
    (source : List Bool) (slot : ℕ) :
    (program problem target ⟨k, candidate⟩ oldCell).run
        (source, slot) =
      (oldCell ⟨k, candidate⟩).run (source, slot) := by
  simp [program, hk]

/-- Exact outgoing symbolic cell stream for a physical pop, given
exact printers for all incoming cell streams. -/
theorem program_pop_cell
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (symbolic :
      VerifierCanonicalSymbolicPushPostfix.SymbolicFamily
        problem palette)
    (target : problem.verifierMachine.tm.K)
    (read : problem.verifierMachine.tm.σ →
      Option (problem.verifierMachine.tm.Γ target) →
        problem.verifierMachine.tm.σ)
    (cell : CellKind problem.verifierMachine.tm)
    (oldCell : CellKind problem.verifierMachine.tm →
      Program (List Bool × ℕ) (List (ℕ × ℕ)) I L_countingVerifierCanonicalSymbolicPopPostfix)
    (hcell : ∀ cell source
      (slot : Fin (workingCapacity problem.verifierMachine.tm
        (problem.verifierStackPolynomial.eval source.length))),
      (oldCell cell).run (source, slot.val) =
        (symbolic source
          (.inr (.inr
            ⟨cell.1, slot, cell.2⟩))).postfixTokens)
    (source : List Bool)
    (slot : Fin (workingCapacity problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length))) :
    (program problem target cell oldCell).run
        (source, slot.val) =
      (TM2SymbolicPop.pop problem.verifierMachine.tm
        (workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (palette.dimension
          (problem.verifierStackPolynomial.eval source.length))
        (workingCapacity_positive problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length))
        (symbolic source) target read
        (.inr (.inr
          ⟨cell.1, slot, cell.2⟩))).postfixTokens := by
  rcases cell with ⟨k, candidate⟩
  by_cases hk : k = target
  · subst k
    rw [program_target_run]
    by_cases hnext : slot.val + 1 <
        workingCapacity problem.verifierMachine.tm
          (problem.verifierStackPolynomial.eval source.length)
    · rw [ite_eq_left hnext]
      have h := hcell ⟨target, candidate⟩ source
        ⟨slot.val + 1, hnext⟩
      simp only [TM2SymbolicPop.pop]
      rw [dite_eq_left hnext]
      exact h
    · rw [ite_eq_right hnext]
      simp only [TM2SymbolicPop.pop]
      rw [dite_eq_right hnext]
      by_cases hblank : none = candidate <;>
        simp [boolToken, hblank] <;> rfl
  · rw [program_other_run problem target k hk]
    simpa [TM2SymbolicPop.pop, hk] using
      (hcell ⟨k, candidate⟩ source slot)

end SymPlGH.Problem.VerifierCanonicalSymbolicPopPostfix
