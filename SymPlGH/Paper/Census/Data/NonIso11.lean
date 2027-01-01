module

public import SymPlGH.Paper.Census.Data.NonIso11_0

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem level11_length : level11.length = 51 := by
  decide +kernel

/-- Consecutive representatives with 11 edge occurrences increase. -/
theorem level11_adjacent : ∀ i, i + 1 < level11.length →
    lexLt (level11.getD i dflt) (level11.getD (i + 1) dflt) = true := by
  intro i hi
  rw [level11_length] at hi
  rcases (show (0 ≤ i ∧ i < 50) by omega) with ⟨h₁, h₂⟩
  exacts [adjacent_of_cover _ 0 50 nonIso11_0 i h₁ h₂]

end SymPlGH.Paper.Census
