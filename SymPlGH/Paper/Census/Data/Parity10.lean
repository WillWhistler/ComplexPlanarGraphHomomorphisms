module

public import SymPlGH.Paper.Census.Data.Parity10_0

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The representatives with 10 edge occurrences checked directly. -/
def parityIdx10 : List ℕ := [0, 1, 2, 3]

theorem parity10_check : ∀ i ∈ parityIdx10, (fourCheck (level10.getD i ⟨0, []⟩) &&
    threeCheck (level10.getD i ⟨0, []⟩)) = true := by
  intro i hi
  simp only [parityIdx10, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  exacts [parity10_0, parity10_1, parity10_2, parity10_3]

end SymPlGH.Paper.Census
