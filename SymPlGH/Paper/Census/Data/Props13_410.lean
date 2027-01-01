module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4100 : (graphEndpointDecision (level13.getD 4100 dflt) && connCheck (level13.getD 4100 dflt) &&
    !graphPlanarDecision (level13.getD 4100 dflt)) = true := by
  decide +kernel

theorem props13_4101 : (graphEndpointDecision (level13.getD 4101 dflt) && connCheck (level13.getD 4101 dflt) &&
    !graphPlanarDecision (level13.getD 4101 dflt)) = true := by
  decide +kernel

theorem props13_4102 : (graphEndpointDecision (level13.getD 4102 dflt) && connCheck (level13.getD 4102 dflt) &&
    !graphPlanarDecision (level13.getD 4102 dflt)) = true := by
  decide +kernel

theorem props13_4103 : (graphEndpointDecision (level13.getD 4103 dflt) && connCheck (level13.getD 4103 dflt) &&
    !graphPlanarDecision (level13.getD 4103 dflt)) = true := by
  decide +kernel

theorem props13_4104 : (graphEndpointDecision (level13.getD 4104 dflt) && connCheck (level13.getD 4104 dflt) &&
    !graphPlanarDecision (level13.getD 4104 dflt)) = true := by
  decide +kernel

theorem props13_4105 : (graphEndpointDecision (level13.getD 4105 dflt) && connCheck (level13.getD 4105 dflt) &&
    !graphPlanarDecision (level13.getD 4105 dflt)) = true := by
  decide +kernel

theorem props13_4106 : (graphEndpointDecision (level13.getD 4106 dflt) && connCheck (level13.getD 4106 dflt) &&
    !graphPlanarDecision (level13.getD 4106 dflt)) = true := by
  decide +kernel

theorem props13_4107 : (graphEndpointDecision (level13.getD 4107 dflt) && connCheck (level13.getD 4107 dflt) &&
    !graphPlanarDecision (level13.getD 4107 dflt)) = true := by
  decide +kernel

theorem props13_4108 : (graphEndpointDecision (level13.getD 4108 dflt) && connCheck (level13.getD 4108 dflt) &&
    !graphPlanarDecision (level13.getD 4108 dflt)) = true := by
  decide +kernel

theorem props13_4109 : (graphEndpointDecision (level13.getD 4109 dflt) && connCheck (level13.getD 4109 dflt) &&
    !graphPlanarDecision (level13.getD 4109 dflt)) = true := by
  decide +kernel

theorem props13_chunk410 : ∀ i ∈ List.range' 4100 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4100 ∨ i = 4101 ∨ i = 4102 ∨ i = 4103 ∨ i = 4104 ∨ i = 4105 ∨ i = 4106 ∨ i = 4107 ∨ i = 4108 ∨ i = 4109 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4100, props13_4101, props13_4102, props13_4103, props13_4104, props13_4105, props13_4106, props13_4107, props13_4108, props13_4109]

end SymPlGH.Paper.Census
