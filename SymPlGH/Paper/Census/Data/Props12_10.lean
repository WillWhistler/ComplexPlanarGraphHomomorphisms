module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_100 : (graphEndpointDecision (level12.getD 100 dflt) && connCheck (level12.getD 100 dflt) &&
    !graphPlanarDecision (level12.getD 100 dflt)) = true := by
  decide +kernel

theorem props12_101 : (graphEndpointDecision (level12.getD 101 dflt) && connCheck (level12.getD 101 dflt) &&
    !graphPlanarDecision (level12.getD 101 dflt)) = true := by
  decide +kernel

theorem props12_102 : (graphEndpointDecision (level12.getD 102 dflt) && connCheck (level12.getD 102 dflt) &&
    !graphPlanarDecision (level12.getD 102 dflt)) = true := by
  decide +kernel

theorem props12_103 : (graphEndpointDecision (level12.getD 103 dflt) && connCheck (level12.getD 103 dflt) &&
    !graphPlanarDecision (level12.getD 103 dflt)) = true := by
  decide +kernel

theorem props12_104 : (graphEndpointDecision (level12.getD 104 dflt) && connCheck (level12.getD 104 dflt) &&
    !graphPlanarDecision (level12.getD 104 dflt)) = true := by
  decide +kernel

theorem props12_105 : (graphEndpointDecision (level12.getD 105 dflt) && connCheck (level12.getD 105 dflt) &&
    !graphPlanarDecision (level12.getD 105 dflt)) = true := by
  decide +kernel

theorem props12_106 : (graphEndpointDecision (level12.getD 106 dflt) && connCheck (level12.getD 106 dflt) &&
    !graphPlanarDecision (level12.getD 106 dflt)) = true := by
  decide +kernel

theorem props12_107 : (graphEndpointDecision (level12.getD 107 dflt) && connCheck (level12.getD 107 dflt) &&
    !graphPlanarDecision (level12.getD 107 dflt)) = true := by
  decide +kernel

theorem props12_108 : (graphEndpointDecision (level12.getD 108 dflt) && connCheck (level12.getD 108 dflt) &&
    !graphPlanarDecision (level12.getD 108 dflt)) = true := by
  decide +kernel

theorem props12_109 : (graphEndpointDecision (level12.getD 109 dflt) && connCheck (level12.getD 109 dflt) &&
    !graphPlanarDecision (level12.getD 109 dflt)) = true := by
  decide +kernel

theorem props12_chunk10 : ∀ i ∈ List.range' 100 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_100, props12_101, props12_102, props12_103, props12_104, props12_105, props12_106, props12_107, props12_108, props12_109]

end SymPlGH.Paper.Census
