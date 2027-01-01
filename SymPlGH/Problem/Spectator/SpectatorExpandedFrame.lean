module

public import SymPlGH.Problem.Spectator.SpectatorExpandedOpenValue

/-!
# The finite-raw-type equivalence for the expanded palette

The forward implication uses the finite patterns of the physical
spectator. The reverse implication reads all-zero spins and copy zero,
where the spectator is a strictly positive scalar. Both implications
use the same ordered residual-tag word.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH
open scoped Classical

noncomputable section

variable {l r n period : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- The residual tag, which subtracts the actual mark grades from
the boundary degree. It is read after decoding the expanded labels. -/
def expandedResidualTag (positive : 0 < period)
    (H : ResidueBoundaryGadget (expandedResidue R period positive) word) : Fin n → Fin period :=
  (CyclicBoundaryGadget.collapse positive H).terminalTag positive

/-- The residual tag of an expanded gadget is its terminal tag. -/
@[simp] theorem expandedResidualTag_expand (positive : 0 < period)
    (G : SymPlGH.TwoSorted.CyclicBoundaryGadget R period word) :
    expandedResidualTag positive (CyclicBoundaryGadget.expand positive G) = G.terminalTag positive := by
  rw [expandedResidualTag,CyclicBoundaryGadget.collapse_expand]

end
end SymPlGH.TwoSorted.Spectator
