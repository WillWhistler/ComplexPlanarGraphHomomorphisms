module

public import SymPlGH.Paper.Census.Data.Parity11_0
public import SymPlGH.Paper.Census.Data.Parity11_1
public import SymPlGH.Paper.Census.Data.Parity11_2

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

/-- The representatives with 11 edge occurrences checked directly. -/
def parityIdx11 : List ℕ := [5, 7, 8, 9, 15, 19, 23, 24, 26, 27, 29, 30, 31, 32, 35, 36, 39, 40, 42, 43, 46, 50]

theorem parity11_check : ∀ i ∈ parityIdx11, (fourCheck (level11.getD i ⟨0, []⟩) &&
    threeCheck (level11.getD i ⟨0, []⟩)) = true := by
  intro i hi
  simp only [parityIdx11, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [parity11_5, parity11_7, parity11_8, parity11_9, parity11_15, parity11_19, parity11_23, parity11_24, parity11_26, parity11_27, parity11_29, parity11_30, parity11_31, parity11_32, parity11_35, parity11_36, parity11_39, parity11_40, parity11_42, parity11_43, parity11_46, parity11_50]

end SymPlGH.Paper.Census
