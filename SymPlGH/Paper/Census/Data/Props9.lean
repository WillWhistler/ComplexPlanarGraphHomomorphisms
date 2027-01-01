module

public import SymPlGH.Paper.Census.Data.Props9_0
public import SymPlGH.Paper.Census.Data.NonIso9

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem props9_all : ∀ i < level9.length, (graphEndpointDecision (level9.getD i dflt) && connCheck (level9.getD i dflt) &&
    !graphPlanarDecision (level9.getD i dflt)) = true := by
  intro i hi
  rw [level9_length] at hi
  rcases (show (0 ≤ i ∧ i < 1) by omega) with ⟨h₁, h₂⟩
  exacts [props9_chunk0 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩)]

end SymPlGH.Paper.Census
