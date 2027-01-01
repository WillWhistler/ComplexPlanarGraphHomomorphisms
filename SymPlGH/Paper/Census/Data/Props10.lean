module

public import SymPlGH.Paper.Census.Data.Props10_0
public import SymPlGH.Paper.Census.Data.NonIso10

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem props10_all : ∀ i < level10.length, (graphEndpointDecision (level10.getD i dflt) && connCheck (level10.getD i dflt) &&
    !graphPlanarDecision (level10.getD i dflt)) = true := by
  intro i hi
  rw [level10_length] at hi
  rcases (show (0 ≤ i ∧ i < 6) by omega) with ⟨h₁, h₂⟩
  exacts [props10_chunk0 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩)]

end SymPlGH.Paper.Census
