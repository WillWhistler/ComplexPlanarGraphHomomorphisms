module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_130 : (graphEndpointDecision (level12.getD 130 dflt) && connCheck (level12.getD 130 dflt) &&
    !graphPlanarDecision (level12.getD 130 dflt)) = true := by
  decide +kernel

theorem props12_131 : (graphEndpointDecision (level12.getD 131 dflt) && connCheck (level12.getD 131 dflt) &&
    !graphPlanarDecision (level12.getD 131 dflt)) = true := by
  decide +kernel

theorem props12_132 : (graphEndpointDecision (level12.getD 132 dflt) && connCheck (level12.getD 132 dflt) &&
    !graphPlanarDecision (level12.getD 132 dflt)) = true := by
  decide +kernel

theorem props12_133 : (graphEndpointDecision (level12.getD 133 dflt) && connCheck (level12.getD 133 dflt) &&
    !graphPlanarDecision (level12.getD 133 dflt)) = true := by
  decide +kernel

theorem props12_134 : (graphEndpointDecision (level12.getD 134 dflt) && connCheck (level12.getD 134 dflt) &&
    !graphPlanarDecision (level12.getD 134 dflt)) = true := by
  decide +kernel

theorem props12_135 : (graphEndpointDecision (level12.getD 135 dflt) && connCheck (level12.getD 135 dflt) &&
    !graphPlanarDecision (level12.getD 135 dflt)) = true := by
  decide +kernel

theorem props12_136 : (graphEndpointDecision (level12.getD 136 dflt) && connCheck (level12.getD 136 dflt) &&
    !graphPlanarDecision (level12.getD 136 dflt)) = true := by
  decide +kernel

theorem props12_137 : (graphEndpointDecision (level12.getD 137 dflt) && connCheck (level12.getD 137 dflt) &&
    !graphPlanarDecision (level12.getD 137 dflt)) = true := by
  decide +kernel

theorem props12_138 : (graphEndpointDecision (level12.getD 138 dflt) && connCheck (level12.getD 138 dflt) &&
    !graphPlanarDecision (level12.getD 138 dflt)) = true := by
  decide +kernel

theorem props12_139 : (graphEndpointDecision (level12.getD 139 dflt) && connCheck (level12.getD 139 dflt) &&
    !graphPlanarDecision (level12.getD 139 dflt)) = true := by
  decide +kernel

theorem props12_chunk13 : ∀ i ∈ List.range' 130 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_130, props12_131, props12_132, props12_133, props12_134, props12_135, props12_136, props12_137, props12_138, props12_139]

end SymPlGH.Paper.Census
