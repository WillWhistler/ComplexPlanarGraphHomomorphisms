module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3110 : (graphEndpointDecision (level13.getD 3110 dflt) && connCheck (level13.getD 3110 dflt) &&
    !graphPlanarDecision (level13.getD 3110 dflt)) = true := by
  decide +kernel

theorem props13_3111 : (graphEndpointDecision (level13.getD 3111 dflt) && connCheck (level13.getD 3111 dflt) &&
    !graphPlanarDecision (level13.getD 3111 dflt)) = true := by
  decide +kernel

theorem props13_3112 : (graphEndpointDecision (level13.getD 3112 dflt) && connCheck (level13.getD 3112 dflt) &&
    !graphPlanarDecision (level13.getD 3112 dflt)) = true := by
  decide +kernel

theorem props13_3113 : (graphEndpointDecision (level13.getD 3113 dflt) && connCheck (level13.getD 3113 dflt) &&
    !graphPlanarDecision (level13.getD 3113 dflt)) = true := by
  decide +kernel

theorem props13_3114 : (graphEndpointDecision (level13.getD 3114 dflt) && connCheck (level13.getD 3114 dflt) &&
    !graphPlanarDecision (level13.getD 3114 dflt)) = true := by
  decide +kernel

theorem props13_3115 : (graphEndpointDecision (level13.getD 3115 dflt) && connCheck (level13.getD 3115 dflt) &&
    !graphPlanarDecision (level13.getD 3115 dflt)) = true := by
  decide +kernel

theorem props13_3116 : (graphEndpointDecision (level13.getD 3116 dflt) && connCheck (level13.getD 3116 dflt) &&
    !graphPlanarDecision (level13.getD 3116 dflt)) = true := by
  decide +kernel

theorem props13_3117 : (graphEndpointDecision (level13.getD 3117 dflt) && connCheck (level13.getD 3117 dflt) &&
    !graphPlanarDecision (level13.getD 3117 dflt)) = true := by
  decide +kernel

theorem props13_3118 : (graphEndpointDecision (level13.getD 3118 dflt) && connCheck (level13.getD 3118 dflt) &&
    !graphPlanarDecision (level13.getD 3118 dflt)) = true := by
  decide +kernel

theorem props13_3119 : (graphEndpointDecision (level13.getD 3119 dflt) && connCheck (level13.getD 3119 dflt) &&
    !graphPlanarDecision (level13.getD 3119 dflt)) = true := by
  decide +kernel

theorem props13_chunk311 : ∀ i ∈ List.range' 3110 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3110 ∨ i = 3111 ∨ i = 3112 ∨ i = 3113 ∨ i = 3114 ∨ i = 3115 ∨ i = 3116 ∨ i = 3117 ∨ i = 3118 ∨ i = 3119 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3110, props13_3111, props13_3112, props13_3113, props13_3114, props13_3115, props13_3116, props13_3117, props13_3118, props13_3119]

end SymPlGH.Paper.Census
