module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3300 : (graphEndpointDecision (level13.getD 3300 dflt) && connCheck (level13.getD 3300 dflt) &&
    !graphPlanarDecision (level13.getD 3300 dflt)) = true := by
  decide +kernel

theorem props13_3301 : (graphEndpointDecision (level13.getD 3301 dflt) && connCheck (level13.getD 3301 dflt) &&
    !graphPlanarDecision (level13.getD 3301 dflt)) = true := by
  decide +kernel

theorem props13_3302 : (graphEndpointDecision (level13.getD 3302 dflt) && connCheck (level13.getD 3302 dflt) &&
    !graphPlanarDecision (level13.getD 3302 dflt)) = true := by
  decide +kernel

theorem props13_3303 : (graphEndpointDecision (level13.getD 3303 dflt) && connCheck (level13.getD 3303 dflt) &&
    !graphPlanarDecision (level13.getD 3303 dflt)) = true := by
  decide +kernel

theorem props13_3304 : (graphEndpointDecision (level13.getD 3304 dflt) && connCheck (level13.getD 3304 dflt) &&
    !graphPlanarDecision (level13.getD 3304 dflt)) = true := by
  decide +kernel

theorem props13_3305 : (graphEndpointDecision (level13.getD 3305 dflt) && connCheck (level13.getD 3305 dflt) &&
    !graphPlanarDecision (level13.getD 3305 dflt)) = true := by
  decide +kernel

theorem props13_3306 : (graphEndpointDecision (level13.getD 3306 dflt) && connCheck (level13.getD 3306 dflt) &&
    !graphPlanarDecision (level13.getD 3306 dflt)) = true := by
  decide +kernel

theorem props13_3307 : (graphEndpointDecision (level13.getD 3307 dflt) && connCheck (level13.getD 3307 dflt) &&
    !graphPlanarDecision (level13.getD 3307 dflt)) = true := by
  decide +kernel

theorem props13_3308 : (graphEndpointDecision (level13.getD 3308 dflt) && connCheck (level13.getD 3308 dflt) &&
    !graphPlanarDecision (level13.getD 3308 dflt)) = true := by
  decide +kernel

theorem props13_3309 : (graphEndpointDecision (level13.getD 3309 dflt) && connCheck (level13.getD 3309 dflt) &&
    !graphPlanarDecision (level13.getD 3309 dflt)) = true := by
  decide +kernel

theorem props13_chunk330 : ∀ i ∈ List.range' 3300 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3300 ∨ i = 3301 ∨ i = 3302 ∨ i = 3303 ∨ i = 3304 ∨ i = 3305 ∨ i = 3306 ∨ i = 3307 ∨ i = 3308 ∨ i = 3309 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3300, props13_3301, props13_3302, props13_3303, props13_3304, props13_3305, props13_3306, props13_3307, props13_3308, props13_3309]

end SymPlGH.Paper.Census
