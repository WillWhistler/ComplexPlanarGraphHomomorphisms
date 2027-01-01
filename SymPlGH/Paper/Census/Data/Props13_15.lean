module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_150 : (graphEndpointDecision (level13.getD 150 dflt) && connCheck (level13.getD 150 dflt) &&
    !graphPlanarDecision (level13.getD 150 dflt)) = true := by
  decide +kernel

theorem props13_151 : (graphEndpointDecision (level13.getD 151 dflt) && connCheck (level13.getD 151 dflt) &&
    !graphPlanarDecision (level13.getD 151 dflt)) = true := by
  decide +kernel

theorem props13_152 : (graphEndpointDecision (level13.getD 152 dflt) && connCheck (level13.getD 152 dflt) &&
    !graphPlanarDecision (level13.getD 152 dflt)) = true := by
  decide +kernel

theorem props13_153 : (graphEndpointDecision (level13.getD 153 dflt) && connCheck (level13.getD 153 dflt) &&
    !graphPlanarDecision (level13.getD 153 dflt)) = true := by
  decide +kernel

theorem props13_154 : (graphEndpointDecision (level13.getD 154 dflt) && connCheck (level13.getD 154 dflt) &&
    !graphPlanarDecision (level13.getD 154 dflt)) = true := by
  decide +kernel

theorem props13_155 : (graphEndpointDecision (level13.getD 155 dflt) && connCheck (level13.getD 155 dflt) &&
    !graphPlanarDecision (level13.getD 155 dflt)) = true := by
  decide +kernel

theorem props13_156 : (graphEndpointDecision (level13.getD 156 dflt) && connCheck (level13.getD 156 dflt) &&
    !graphPlanarDecision (level13.getD 156 dflt)) = true := by
  decide +kernel

theorem props13_157 : (graphEndpointDecision (level13.getD 157 dflt) && connCheck (level13.getD 157 dflt) &&
    !graphPlanarDecision (level13.getD 157 dflt)) = true := by
  decide +kernel

theorem props13_158 : (graphEndpointDecision (level13.getD 158 dflt) && connCheck (level13.getD 158 dflt) &&
    !graphPlanarDecision (level13.getD 158 dflt)) = true := by
  decide +kernel

theorem props13_159 : (graphEndpointDecision (level13.getD 159 dflt) && connCheck (level13.getD 159 dflt) &&
    !graphPlanarDecision (level13.getD 159 dflt)) = true := by
  decide +kernel

theorem props13_chunk15 : ∀ i ∈ List.range' 150 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_150, props13_151, props13_152, props13_153, props13_154, props13_155, props13_156, props13_157, props13_158, props13_159]

end SymPlGH.Paper.Census
