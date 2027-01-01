module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCRTLabels
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract

/-!
# Costed parallel component solvers for coprime cyclic systems

Two fixed-modulus solver programs run on their physically printed
component words. Both succeed exactly when the valid product-modulus
source has a solution.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

noncomputable abbrev OptionalCoset :=
  optionBitEncoding cosetEncoding
noncomputable abbrev PairOutput :=
  prodBitEncoding OptionalCoset OptionalCoset

/-- Apply the two supplied costed fixed-modulus solvers to the
corresponding physical component systems. -/
noncomputable def cyclicComponentSolverPairProgram
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) :
    Program SystemWord (Option CosetWord × Option CosetWord)
      sizedSystemEncoding PairOutput :=
  ((left.solve.comp (cyclicComponentSystemProgram m)).fanout
    (right.solve.comp (cyclicComponentSystemProgram n)))

/-- The paired component solver runs both solvers on the reduced systems. -/
@[simp] theorem cyclicComponentSolverPairProgram_run
    {m n : ℕ} (left : SizedSolver m)
    (right : SizedSolver n) (system : SystemWord) :
    (cyclicComponentSolverPairProgram left right).run system =
      (left.solve.run (cyclicComponentSystem m system),
        right.solve.run (cyclicComponentSystem n system)) := by
  simp [cyclicComponentSolverPairProgram]

/-- On a valid coprime-product source, both component solvers
return a coset exactly when the original system is satisfiable. -/
theorem cyclicComponentSolverPairProgram_both_present_iff
    {m n : ℕ} (hcoprime : m.Coprime n)
    (left : SizedSolver m) (right : SizedSolver n)
    (system : SystemWord)
    (hvalid : SystemValid (m * n) system) :
    let result :=
      (cyclicComponentSolverPairProgram left right).run system
    (result.1 ≠ none ∧ result.2 ≠ none) ↔
      ∃ labels : List ℕ,
        SystemSolution (m * n) system labels := by
  rw [cyclicComponentSolverPairProgram_run]
  have hsolutions := cyclicComponentSystem_pair_exists_iff
    m n hcoprime left.positive right.positive system hvalid
  constructor
  · rintro ⟨hleft, hright⟩
    apply hsolutions.2
    constructor
    · by_contra hnone
      exact hleft ((left.noneIff _).2 hnone)
    · by_contra hnone
      exact hright ((right.noneIff _).2 hnone)
  · intro hsource
    obtain ⟨⟨leftLabels, hleftSolution⟩,
      ⟨rightLabels, hrightSolution⟩⟩ := hsolutions.1 hsource
    constructor
    · intro hnone
      exact ((left.noneIff _).1 hnone)
        ⟨leftLabels, hleftSolution⟩
    · intro hnone
      exact ((right.noneIff _).1 hnone)
        ⟨rightLabels, hrightSolution⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
