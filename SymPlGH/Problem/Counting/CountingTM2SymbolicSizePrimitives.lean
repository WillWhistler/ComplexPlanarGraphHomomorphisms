module

public import SymPlGH.Problem.Counting.CountingTM2BoundaryStepCircuit

/-!
# Width-independent sizes of symbolic TM2 primitives

The lookup tables in a fixed finite machine have constant cardinality.
These bounds depend on the largest input formula, the machine's finite
state set, and a target stack's finite reachable alphabet. They do not
depend on the public tableau width or the temporary working capacity.
-/

@[expose] public section

namespace SymPlGH.Problem.TM2SymbolicSizePrimitives

open scoped Classical
open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.TM2FiniteBitCoding
open SymPlGH.Problem.TM2SymbolicConfiguration
open SymPlGH.Problem.TM2SymbolicControl
open SymPlGH.Problem.TM2SymbolicPeek

/-- A conservative bound after one finite-state lookup. The first
summand covers unchanged coordinates. -/
noncomputable def stateBound (tm : Turing.FinTM2)
    (limit : ℕ) : ℕ :=
  letI : Fintype tm.σ := tm.σFin
  limit + 1 + (max 1 limit + 4) * Fintype.card tm.σ

/-- A conservative bound after one lookup of state and stack top. -/
noncomputable def readBound (tm : Turing.FinTM2)
    (target : tm.K) (limit : ℕ) : ℕ :=
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype (ReachableStackSymbol tm target) :=
    reachableStackSymbolFintype tm target
  limit + 1 +
    (max 1 (limit + limit + 1) + 4) *
      (Fintype.card tm.σ *
        Fintype.card (Option (ReachableStackSymbol tm target)))

end SymPlGH.Problem.TM2SymbolicSizePrimitives
