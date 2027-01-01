module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_140 : (graphEndpointDecision (level13.getD 140 dflt) && connCheck (level13.getD 140 dflt) &&
    !graphPlanarDecision (level13.getD 140 dflt)) = true := by
  decide +kernel

theorem props13_141 : (graphEndpointDecision (level13.getD 141 dflt) && connCheck (level13.getD 141 dflt) &&
    !graphPlanarDecision (level13.getD 141 dflt)) = true := by
  decide +kernel

theorem props13_142 : (graphEndpointDecision (level13.getD 142 dflt) && connCheck (level13.getD 142 dflt) &&
    !graphPlanarDecision (level13.getD 142 dflt)) = true := by
  decide +kernel

theorem props13_143 : (graphEndpointDecision (level13.getD 143 dflt) && connCheck (level13.getD 143 dflt) &&
    !graphPlanarDecision (level13.getD 143 dflt)) = true := by
  decide +kernel

theorem props13_144 : (graphEndpointDecision (level13.getD 144 dflt) && connCheck (level13.getD 144 dflt) &&
    !graphPlanarDecision (level13.getD 144 dflt)) = true := by
  decide +kernel

theorem props13_145 : (graphEndpointDecision (level13.getD 145 dflt) && connCheck (level13.getD 145 dflt) &&
    !graphPlanarDecision (level13.getD 145 dflt)) = true := by
  decide +kernel

theorem props13_146 : (graphEndpointDecision (level13.getD 146 dflt) && connCheck (level13.getD 146 dflt) &&
    !graphPlanarDecision (level13.getD 146 dflt)) = true := by
  decide +kernel

theorem props13_147 : (graphEndpointDecision (level13.getD 147 dflt) && connCheck (level13.getD 147 dflt) &&
    !graphPlanarDecision (level13.getD 147 dflt)) = true := by
  decide +kernel

theorem props13_148 : (graphEndpointDecision (level13.getD 148 dflt) && connCheck (level13.getD 148 dflt) &&
    !graphPlanarDecision (level13.getD 148 dflt)) = true := by
  decide +kernel

theorem props13_149 : (graphEndpointDecision (level13.getD 149 dflt) && connCheck (level13.getD 149 dflt) &&
    !graphPlanarDecision (level13.getD 149 dflt)) = true := by
  decide +kernel

theorem props13_chunk14 : ∀ i ∈ List.range' 140 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_140, props13_141, props13_142, props13_143, props13_144, props13_145, props13_146, props13_147, props13_148, props13_149]

end SymPlGH.Paper.Census
