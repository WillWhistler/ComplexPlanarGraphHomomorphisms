module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_130 : (graphEndpointDecision (level13.getD 130 dflt) && connCheck (level13.getD 130 dflt) &&
    !graphPlanarDecision (level13.getD 130 dflt)) = true := by
  decide +kernel

theorem props13_131 : (graphEndpointDecision (level13.getD 131 dflt) && connCheck (level13.getD 131 dflt) &&
    !graphPlanarDecision (level13.getD 131 dflt)) = true := by
  decide +kernel

theorem props13_132 : (graphEndpointDecision (level13.getD 132 dflt) && connCheck (level13.getD 132 dflt) &&
    !graphPlanarDecision (level13.getD 132 dflt)) = true := by
  decide +kernel

theorem props13_133 : (graphEndpointDecision (level13.getD 133 dflt) && connCheck (level13.getD 133 dflt) &&
    !graphPlanarDecision (level13.getD 133 dflt)) = true := by
  decide +kernel

theorem props13_134 : (graphEndpointDecision (level13.getD 134 dflt) && connCheck (level13.getD 134 dflt) &&
    !graphPlanarDecision (level13.getD 134 dflt)) = true := by
  decide +kernel

theorem props13_135 : (graphEndpointDecision (level13.getD 135 dflt) && connCheck (level13.getD 135 dflt) &&
    !graphPlanarDecision (level13.getD 135 dflt)) = true := by
  decide +kernel

theorem props13_136 : (graphEndpointDecision (level13.getD 136 dflt) && connCheck (level13.getD 136 dflt) &&
    !graphPlanarDecision (level13.getD 136 dflt)) = true := by
  decide +kernel

theorem props13_137 : (graphEndpointDecision (level13.getD 137 dflt) && connCheck (level13.getD 137 dflt) &&
    !graphPlanarDecision (level13.getD 137 dflt)) = true := by
  decide +kernel

theorem props13_138 : (graphEndpointDecision (level13.getD 138 dflt) && connCheck (level13.getD 138 dflt) &&
    !graphPlanarDecision (level13.getD 138 dflt)) = true := by
  decide +kernel

theorem props13_139 : (graphEndpointDecision (level13.getD 139 dflt) && connCheck (level13.getD 139 dflt) &&
    !graphPlanarDecision (level13.getD 139 dflt)) = true := by
  decide +kernel

theorem props13_chunk13 : ∀ i ∈ List.range' 130 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_130, props13_131, props13_132, props13_133, props13_134, props13_135, props13_136, props13_137, props13_138, props13_139]

end SymPlGH.Paper.Census
