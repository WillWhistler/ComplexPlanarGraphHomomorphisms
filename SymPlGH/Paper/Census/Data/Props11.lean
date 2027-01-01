module

public import SymPlGH.Paper.Census.Data.Props11_0
public import SymPlGH.Paper.Census.Data.Props11_1
public import SymPlGH.Paper.Census.Data.Props11_2
public import SymPlGH.Paper.Census.Data.Props11_3
public import SymPlGH.Paper.Census.Data.Props11_4
public import SymPlGH.Paper.Census.Data.Props11_5
public import SymPlGH.Paper.Census.Data.NonIso11

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem props11_all : ∀ i < level11.length, (graphEndpointDecision (level11.getD i dflt) && connCheck (level11.getD i dflt) &&
    !graphPlanarDecision (level11.getD i dflt)) = true := by
  intro i hi
  rw [level11_length] at hi
  rcases (show (0 ≤ i ∧ i < 10) ∨ (10 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 30) ∨ (30 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 51) by omega) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [props11_chunk0 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props11_chunk1 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props11_chunk2 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props11_chunk3 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props11_chunk4 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩), props11_chunk5 i (List.mem_range'_1.mpr ⟨h₁, by omega⟩)]

end SymPlGH.Paper.Census
