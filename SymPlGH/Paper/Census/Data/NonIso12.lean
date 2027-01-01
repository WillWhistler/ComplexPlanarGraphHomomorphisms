module

public import SymPlGH.Paper.Census.Data.NonIso12_0
public import SymPlGH.Paper.Census.Data.NonIso12_1
public import SymPlGH.Paper.Census.Data.NonIso12_2
public import SymPlGH.Paper.Census.Data.NonIso12_3
public import SymPlGH.Paper.Census.Data.NonIso12_4
public import SymPlGH.Paper.Census.Data.NonIso12_5
public import SymPlGH.Paper.Census.Data.NonIso12_6
public import SymPlGH.Paper.Census.Data.NonIso12_7
public import SymPlGH.Paper.Census.Data.NonIso12_8
public import SymPlGH.Paper.Census.Data.NonIso12_9
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

theorem level12_length : level12.length = 462 := by
  decide +kernel

/-- Consecutive representatives with 12 edge occurrences increase. -/
theorem level12_adjacent : ∀ i, i + 1 < level12.length →
    lexLt (level12.getD i dflt) (level12.getD (i + 1) dflt) = true := by
  intro i hi
  rw [level12_length] at hi
  rcases (show (0 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 100) ∨ (100 ≤ i ∧ i < 150) ∨ (150 ≤ i ∧ i < 200) ∨ (200 ≤ i ∧ i < 250) ∨ (250 ≤ i ∧ i < 300) ∨ (300 ≤ i ∧ i < 350) ∨ (350 ≤ i ∧ i < 400) ∨ (400 ≤ i ∧ i < 450) ∨ (450 ≤ i ∧ i < 461) by omega) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [adjacent_of_cover _ 0 50 nonIso12_0 i h₁ h₂, adjacent_of_cover _ 50 100 nonIso12_1 i h₁ h₂, adjacent_of_cover _ 100 150 nonIso12_2 i h₁ h₂, adjacent_of_cover _ 150 200 nonIso12_3 i h₁ h₂, adjacent_of_cover _ 200 250 nonIso12_4 i h₁ h₂, adjacent_of_cover _ 250 300 nonIso12_5 i h₁ h₂, adjacent_of_cover _ 300 350 nonIso12_6 i h₁ h₂, adjacent_of_cover _ 350 400 nonIso12_7 i h₁ h₂, adjacent_of_cover _ 400 450 nonIso12_8 i h₁ h₂, adjacent_of_cover _ 450 461 nonIso12_9 i h₁ h₂]

end SymPlGH.Paper.Census
