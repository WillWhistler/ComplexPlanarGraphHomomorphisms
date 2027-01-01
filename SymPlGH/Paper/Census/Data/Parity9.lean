module

public import SymPlGH.Paper.Census.Data.Parity9_0

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The representatives with 9 edge occurrences checked directly. -/
def parityIdx9 : List ℕ := [0]

theorem parity9_check : ∀ i ∈ parityIdx9, (fourCheck (level9.getD i ⟨0, []⟩) &&
    threeCheck (level9.getD i ⟨0, []⟩)) = true := by
  intro i hi
  simp only [parityIdx9, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl
  exacts [parity9_0]

end SymPlGH.Paper.Census
