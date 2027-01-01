module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTOptionPair
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedValidityProgram

/-!
# Product-source guard for paired cyclic CRT solvers

Reduction modulo the two factors can erase a malformed coefficient or
target. This program first checks the original product-modulus source,
then runs the paired component solvers. Its `none` answer therefore has
the exact source-system meaning on every input word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable abbrev FiniteNetworkCyclicCRTGuardedPair.Pair :=
  prodBitEncoding cosetEncoding cosetEncoding
open FiniteNetworkCyclicCRTGuardedPair
noncomputable abbrev FiniteNetworkCyclicCRTGuardedPair.Output := optionBitEncoding Pair

/-- Validate the original product-modulus word before projecting it to
the two component solvers. -/
noncomputable def cyclicCRTGuardedPairProgram
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) :
    Program SystemWord (Option (CosetWord × CosetWord))
      sizedSystemEncoding Output := by
  let I := sizedSystemEncoding
  let valid : Program SystemWord Bool I boolBitEncoding :=
    cyclicSizedSystemValidProgram (m * n)
  let paired : Program SystemWord
      (Option (CosetWord × CosetWord)) I Output :=
    cyclicComponentSolverOptionPairProgram left right
  let failed : Program SystemWord
      (Option (CosetWord × CosetWord)) I Output :=
    constant I Output none
  exact (selectByBool Output).comp
    (valid.fanout (paired.fanout failed))

/-- The guarded pair program runs the two component solvers on a valid system. -/
@[simp] theorem cyclicCRTGuardedPairProgram_run
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) (system : SystemWord) :
    (cyclicCRTGuardedPairProgram left right).run system =
      if (cyclicSizedSystemValidProgram (m * n)).run system then
        (cyclicComponentSolverOptionPairProgram
          left right).run system
      else none := by
  simp [cyclicCRTGuardedPairProgram]

/-- The guarded pair rejects exactly the unsatisfiable product
system, including every malformed source word. -/
theorem cyclicCRTGuardedPairProgram_none_iff
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n)
    (system : SystemWord) :
    (cyclicCRTGuardedPairProgram left right).run system =
      none ↔
        ¬ ∃ labels : List ℕ,
          SystemSolution (m * n) system labels := by
  rw [cyclicCRTGuardedPairProgram_run]
  by_cases hvalid : SystemValid (m * n) system
  · rw [(cyclicSizedSystemValidProgram_run_iff
      (m * n) system).2 hvalid]
    exact cyclicComponentSolverOptionPairProgram_none_iff
      hcoprime left right system hvalid
  · have hcheck :
        (cyclicSizedSystemValidProgram (m * n)).run system =
          false := by
      cases h : (cyclicSizedSystemValidProgram
        (m * n)).run system with
      | false => rfl
      | true =>
        exact False.elim (hvalid
          ((cyclicSizedSystemValidProgram_run_iff
            (m * n) system).1 h))
    simp only [hcheck, Bool.false_eq_true, ↓reduceIte,
      true_iff]
    rintro ⟨labels, hsolution⟩
    exact hvalid hsolution.1

/-- A successful guard has checked the original source and retained
two canonical cosets at its declared dimension. -/
theorem cyclicCRTGuardedPairProgram_someValid
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) (system : SystemWord)
    (cosets : CosetWord × CosetWord)
    (hrun : (cyclicCRTGuardedPairProgram left right).run
      system = some cosets) :
    SystemValid (m * n) system ∧
      cosets.1.1 = system.1 ∧
      cosets.2.1 = system.1 ∧
      CosetValid m cosets.1 ∧
      CosetValid n cosets.2 := by
  rw [cyclicCRTGuardedPairProgram_run] at hrun
  cases hcheck :
      (cyclicSizedSystemValidProgram (m * n)).run
        system with
  | false => simp [hcheck] at hrun
  | true =>
    have hvalid := (cyclicSizedSystemValidProgram_run_iff
      (m * n) system).1 hcheck
    rw [hcheck, ite_eq_left rfl] at hrun
    exact ⟨hvalid,
      cyclicComponentSolverOptionPairProgram_someValid
        left right system cosets hrun⟩

/-- Each successful component payload denotes exactly the solution
set of its printed component system. -/
theorem cyclicCRTGuardedPairProgram_someExactComponents
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) (system : SystemWord)
    (cosets : CosetWord × CosetWord)
    (hrun : (cyclicCRTGuardedPairProgram left right).run
      system = some cosets) (labels : List ℕ) :
    (CosetContains m cosets.1 labels ↔
      SystemSolution m (cyclicComponentSystem m system)
        labels) ∧
    (CosetContains n cosets.2 labels ↔
      SystemSolution n (cyclicComponentSystem n system)
        labels) := by
  rw [cyclicCRTGuardedPairProgram_run] at hrun
  cases hcheck :
      (cyclicSizedSystemValidProgram (m * n)).run
        system with
  | false => simp [hcheck] at hrun
  | true =>
    rw [hcheck, ite_eq_left rfl,
      cyclicComponentSolverOptionPairProgram_run] at hrun
    cases hleft : left.solve.run
        (cyclicComponentSystem m system) with
    | none => simp [hleft] at hrun
    | some leftCoset =>
      cases hright : right.solve.run
          (cyclicComponentSystem n system) with
      | none => simp [hleft, hright] at hrun
      | some rightCoset =>
        simp [hleft, hright] at hrun
        cases hrun
        exact ⟨left.someExact _ _ hleft labels,
          right.someExact _ _ hright labels⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
