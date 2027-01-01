module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3060 : (graphEndpointDecision (level13.getD 3060 dflt) && connCheck (level13.getD 3060 dflt) &&
    !graphPlanarDecision (level13.getD 3060 dflt)) = true := by
  decide +kernel

theorem props13_3061 : (graphEndpointDecision (level13.getD 3061 dflt) && connCheck (level13.getD 3061 dflt) &&
    !graphPlanarDecision (level13.getD 3061 dflt)) = true := by
  decide +kernel

theorem props13_3062 : (graphEndpointDecision (level13.getD 3062 dflt) && connCheck (level13.getD 3062 dflt) &&
    !graphPlanarDecision (level13.getD 3062 dflt)) = true := by
  decide +kernel

theorem props13_3063 : (graphEndpointDecision (level13.getD 3063 dflt) && connCheck (level13.getD 3063 dflt) &&
    !graphPlanarDecision (level13.getD 3063 dflt)) = true := by
  decide +kernel

theorem props13_3064 : (graphEndpointDecision (level13.getD 3064 dflt) && connCheck (level13.getD 3064 dflt) &&
    !graphPlanarDecision (level13.getD 3064 dflt)) = true := by
  decide +kernel

theorem props13_3065 : (graphEndpointDecision (level13.getD 3065 dflt) && connCheck (level13.getD 3065 dflt) &&
    !graphPlanarDecision (level13.getD 3065 dflt)) = true := by
  decide +kernel

theorem props13_3066 : (graphEndpointDecision (level13.getD 3066 dflt) && connCheck (level13.getD 3066 dflt) &&
    !graphPlanarDecision (level13.getD 3066 dflt)) = true := by
  decide +kernel

theorem props13_3067 : (graphEndpointDecision (level13.getD 3067 dflt) && connCheck (level13.getD 3067 dflt) &&
    !graphPlanarDecision (level13.getD 3067 dflt)) = true := by
  decide +kernel

theorem props13_3068 : (graphEndpointDecision (level13.getD 3068 dflt) && connCheck (level13.getD 3068 dflt) &&
    !graphPlanarDecision (level13.getD 3068 dflt)) = true := by
  decide +kernel

theorem props13_3069 : (graphEndpointDecision (level13.getD 3069 dflt) && connCheck (level13.getD 3069 dflt) &&
    !graphPlanarDecision (level13.getD 3069 dflt)) = true := by
  decide +kernel

theorem props13_chunk306 : ∀ i ∈ List.range' 3060 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3060 ∨ i = 3061 ∨ i = 3062 ∨ i = 3063 ∨ i = 3064 ∨ i = 3065 ∨ i = 3066 ∨ i = 3067 ∨ i = 3068 ∨ i = 3069 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3060, props13_3061, props13_3062, props13_3063, props13_3064, props13_3065, props13_3066, props13_3067, props13_3068, props13_3069]

end SymPlGH.Paper.Census
