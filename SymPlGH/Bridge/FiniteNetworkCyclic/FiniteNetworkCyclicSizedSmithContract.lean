module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSystem

/-!
# Dimension-paid fixed-cyclic Smith solver contract

The declared variable count is represented in unary, while indices,
coefficients and targets retain their binary encoding. The semantic
solution and coset predicates are those of the numeric fixed-cyclic
system contract.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A standard-TM2 solver for variable-size systems over one fixed
cyclic ring, with an input encoding that pays for every variable. -/
structure SizedSolver (modulus : ℕ) where
  positive : 0 < modulus
  solve : Program SystemWord (Option CosetWord)
    sizedSystemEncoding (optionBitEncoding cosetEncoding)
  noneIff : ∀ system : SystemWord,
    solve.run system = none ↔
      ¬ ∃ labels : List ℕ,
        SystemSolution modulus system labels
  someValid : ∀ system : SystemWord,
    ∀ coset : CosetWord,
      solve.run system = some coset →
        coset.1 = system.1 ∧ CosetValid modulus coset
  someExact : ∀ system : SystemWord,
    ∀ coset : CosetWord,
      solve.run system = some coset →
        ∀ labels : List ℕ,
          CosetContains modulus coset labels ↔
            SystemSolution modulus system labels

/-- A sized cyclic solver runs in polynomial time. -/
theorem SizedSolver.polytime
    {modulus : ℕ} (solver : SizedSolver modulus) :
    PolytimeComputable sizedSystemEncoding
      (optionBitEncoding cosetEncoding) solver.solve.run :=
  solver.solve.polytime

/-- A sized cyclic solver has polynomial output size. -/
theorem SizedSolver.outputSize
    {modulus : ℕ} (solver : SizedSolver modulus) :
    PolynomialOutputSize sizedSystemEncoding
      (optionBitEncoding cosetEncoding) solver.solve.run :=
  solver.solve.outputSize

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
