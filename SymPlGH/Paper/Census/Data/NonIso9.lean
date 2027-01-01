module

public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Paper.Census.Data.Levels

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem level9_length : level9.length = 1 := by
  decide +kernel

/-- Consecutive representatives with 9 edge occurrences increase. -/
theorem level9_adjacent : ∀ i, i + 1 < level9.length →
    lexLt (level9.getD i dflt) (level9.getD (i + 1) dflt) = true := by
  intro i hi
  rw [level9_length] at hi
  omega

end SymPlGH.Paper.Census
