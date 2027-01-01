module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTComponentSolveProgram
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Finite

/-!
# Physical pairing of optional cyclic component cosets

The combined option is present exactly when both component solvers
print a coset. Its payload retains both physical coset words for the
subsequent CRT merge printer.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable abbrev FiniteNetworkCyclicCRTOptionPair.O := optionBitEncoding cosetEncoding
open FiniteNetworkCyclicCRTOptionPair
noncomputable abbrev FiniteNetworkCyclicCRTOptionPair.Pair :=
  prodBitEncoding cosetEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicCRTOptionPair.Input := prodBitEncoding O O
noncomputable abbrev FiniteNetworkCyclicCRTOptionPair.Output := optionBitEncoding Pair

/-- A standard-TM2 option pair constructor for two encoded cosets. -/
noncomputable def optionPairCosetProgram :
    Program (Option CosetWord × Option CosetWord)
      (Option (CosetWord × CosetWord)) Input Output := by
  let left : Program _ (Option CosetWord) Input O :=
    projectFirst O O
  let right : Program _ (Option CosetWord) Input O :=
    projectSecond O O
  let leftPresent : Program _ Bool Input boolBitEncoding :=
    (optionIsSome cosetEncoding).comp left
  let rightPresent : Program _ Bool Input boolBitEncoding :=
    (optionIsSome cosetEncoding).comp right
  let both : Program _ Bool Input boolBitEncoding :=
    (ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)).comp
      (leftPresent.fanout rightPresent)
  let payload : Program _ (CosetWord × CosetWord) Input Pair :=
    ((optionGetD cosetEncoding (0, ([], []))).comp left).fanout
      ((optionGetD cosetEncoding (0, ([], []))).comp right)
  let present : Program _ (Option (CosetWord × CosetWord))
      Input Output := (optionSome Pair).comp payload
  let absent : Program _ (Option (CosetWord × CosetWord))
      Input Output := constant Input Output none
  exact (selectByBool Output).comp
    (both.fanout (present.fanout absent))

/-- The option pair program pairs two optional cosets when both are present. -/
@[simp] theorem optionPairCosetProgram_run
    (left right : Option CosetWord) :
    optionPairCosetProgram.run (left, right) =
      left.bind fun l => right.map fun r => (l, r) := by
  cases left <;> cases right <;>
    simp [optionPairCosetProgram]

/-- The component solvers' physical pair becomes a single optional
pair, ready for the costed CRT coset merge. -/
noncomputable def cyclicComponentSolverOptionPairProgram
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) :
    Program SystemWord (Option (CosetWord × CosetWord))
      sizedSystemEncoding Output :=
  optionPairCosetProgram.comp
    (cyclicComponentSolverPairProgram left right)

/-- The optional paired solver runs both solvers and pairs their results. -/
@[simp] theorem cyclicComponentSolverOptionPairProgram_run
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) (system : SystemWord) :
    (cyclicComponentSolverOptionPairProgram left right).run
      system =
      (left.solve.run (cyclicComponentSystem m system)).bind
        (fun l =>
          (right.solve.run (cyclicComponentSystem n system)).map
            (fun r => (l, r))) := by
  simp [cyclicComponentSolverOptionPairProgram]

/-- Both component solvers print a coset exactly when the valid
product-modulus source has a solution. -/
theorem cyclicComponentSolverOptionPairProgram_none_iff
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n)
    (system : SystemWord)
    (hvalid : SystemValid (m * n) system) :
    (cyclicComponentSolverOptionPairProgram left right).run
      system = none ↔
        ¬ ∃ labels : List ℕ,
          SystemSolution (m * n) system labels := by
  have hpair := cyclicComponentSolverPairProgram_both_present_iff
    hcoprime left right system hvalid
  simp only [cyclicComponentSolverPairProgram_run] at hpair
  rw [cyclicComponentSolverOptionPairProgram_run]
  cases hleft : left.solve.run (cyclicComponentSystem m system) <;>
    cases hright : right.solve.run (cyclicComponentSystem n system) <;>
      simp_all

/-- A successful optional pair retains canonical component cosets
at the original declared width. -/
theorem cyclicComponentSolverOptionPairProgram_someValid
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) (system : SystemWord)
    (cosets : CosetWord × CosetWord)
    (hrun : (cyclicComponentSolverOptionPairProgram
      left right).run system = some cosets) :
    cosets.1.1 = system.1 ∧ cosets.2.1 = system.1 ∧
      CosetValid m cosets.1 ∧ CosetValid n cosets.2 := by
  rw [cyclicComponentSolverOptionPairProgram_run] at hrun
  cases hleft : left.solve.run (cyclicComponentSystem m system) with
  | none => simp [hleft] at hrun
  | some leftCoset =>
    cases hright : right.solve.run
        (cyclicComponentSystem n system) with
    | none => simp [hleft, hright] at hrun
    | some rightCoset =>
      simp [hleft, hright] at hrun
      cases hrun
      have hl := left.someValid _ _ hleft
      have hr := right.someValid _ _ hright
      simpa [cyclicComponentSystem] using
        ⟨hl.1, hr.1, hl.2, hr.2⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
