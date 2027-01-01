module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeDiscPhysicalEdges
public import SymPlGH.Problem.Counting.CountingOneInThreeCNF
public import Mathlib.Data.Fintype.Perm

/-!
# One common frame across all guarded clause fibres

The local guarded cell has zero or one colouring for a fixed frame and
three Boolean inputs.  This file composes one copy per *occurrence
row* of a finite positive one-in-three formula.  Repeated variables
are read from one assignment, and all clauses use one colour frame.

The product is a semantic target for a physical map
decomposition.  It makes no claim that arbitrary separately embedded
cells have the required planar corridors or form an official query.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators

namespace PositiveOneInThreeCNF

/-- The three source bits of the clause at a numeric occurrence row. -/
def rowBits (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool)
    (row : Fin formula.clauses.length) : Fin 3 → Bool :=
  let clause := formula.clauses.get row
  ![bits clause.1, bits clause.2.1, bits clause.2.2]

/-- Formula satisfaction is exactly satisfaction of every numbered
clause occurrence row, including rows with repeated variables. -/
theorem satisfies_iff_all_rows (formula : PositiveOneInThreeCNF)
    (bits : Fin formula.varCount → Bool) :
    formula.Satisfies bits ↔
      ∀ row : Fin formula.clauses.length,
        OneInThree (formula.rowBits bits row 0)
          (formula.rowBits bits row 1)
          (formula.rowBits bits row 2) := by
  unfold Satisfies
  rw [List.forall_mem_iff_get]
  rfl

end PositiveOneInThreeCNF

end SymPlGH.Problem
