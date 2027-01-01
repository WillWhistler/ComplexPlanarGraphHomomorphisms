module

public import SymPlGH.Paper.Census.Data.NonIso10_0

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem level10_length : level10.length = 6 := by
  decide +kernel

/-- Consecutive representatives with 10 edge occurrences increase. -/
theorem level10_adjacent : ∀ i, i + 1 < level10.length →
    lexLt (level10.getD i dflt) (level10.getD (i + 1) dflt) = true := by
  intro i hi
  rw [level10_length] at hi
  rcases (show (0 ≤ i ∧ i < 5) by omega) with ⟨h₁, h₂⟩
  exacts [adjacent_of_cover _ 0 5 nonIso10_0 i h₁ h₂]

end SymPlGH.Paper.Census
