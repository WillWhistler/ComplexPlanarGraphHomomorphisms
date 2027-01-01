module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_120 : (graphEndpointDecision (level13.getD 120 dflt) && connCheck (level13.getD 120 dflt) &&
    !graphPlanarDecision (level13.getD 120 dflt)) = true := by
  decide +kernel

theorem props13_121 : (graphEndpointDecision (level13.getD 121 dflt) && connCheck (level13.getD 121 dflt) &&
    !graphPlanarDecision (level13.getD 121 dflt)) = true := by
  decide +kernel

theorem props13_122 : (graphEndpointDecision (level13.getD 122 dflt) && connCheck (level13.getD 122 dflt) &&
    !graphPlanarDecision (level13.getD 122 dflt)) = true := by
  decide +kernel

theorem props13_123 : (graphEndpointDecision (level13.getD 123 dflt) && connCheck (level13.getD 123 dflt) &&
    !graphPlanarDecision (level13.getD 123 dflt)) = true := by
  decide +kernel

theorem props13_124 : (graphEndpointDecision (level13.getD 124 dflt) && connCheck (level13.getD 124 dflt) &&
    !graphPlanarDecision (level13.getD 124 dflt)) = true := by
  decide +kernel

theorem props13_125 : (graphEndpointDecision (level13.getD 125 dflt) && connCheck (level13.getD 125 dflt) &&
    !graphPlanarDecision (level13.getD 125 dflt)) = true := by
  decide +kernel

theorem props13_126 : (graphEndpointDecision (level13.getD 126 dflt) && connCheck (level13.getD 126 dflt) &&
    !graphPlanarDecision (level13.getD 126 dflt)) = true := by
  decide +kernel

theorem props13_127 : (graphEndpointDecision (level13.getD 127 dflt) && connCheck (level13.getD 127 dflt) &&
    !graphPlanarDecision (level13.getD 127 dflt)) = true := by
  decide +kernel

theorem props13_128 : (graphEndpointDecision (level13.getD 128 dflt) && connCheck (level13.getD 128 dflt) &&
    !graphPlanarDecision (level13.getD 128 dflt)) = true := by
  decide +kernel

theorem props13_129 : (graphEndpointDecision (level13.getD 129 dflt) && connCheck (level13.getD 129 dflt) &&
    !graphPlanarDecision (level13.getD 129 dflt)) = true := by
  decide +kernel

theorem props13_chunk12 : ∀ i ∈ List.range' 120 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_120, props13_121, props13_122, props13_123, props13_124, props13_125, props13_126, props13_127, props13_128, props13_129]

end SymPlGH.Paper.Census
