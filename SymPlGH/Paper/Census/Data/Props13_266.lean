module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2660 : (graphEndpointDecision (level13.getD 2660 dflt) && connCheck (level13.getD 2660 dflt) &&
    !graphPlanarDecision (level13.getD 2660 dflt)) = true := by
  decide +kernel

theorem props13_2661 : (graphEndpointDecision (level13.getD 2661 dflt) && connCheck (level13.getD 2661 dflt) &&
    !graphPlanarDecision (level13.getD 2661 dflt)) = true := by
  decide +kernel

theorem props13_2662 : (graphEndpointDecision (level13.getD 2662 dflt) && connCheck (level13.getD 2662 dflt) &&
    !graphPlanarDecision (level13.getD 2662 dflt)) = true := by
  decide +kernel

theorem props13_2663 : (graphEndpointDecision (level13.getD 2663 dflt) && connCheck (level13.getD 2663 dflt) &&
    !graphPlanarDecision (level13.getD 2663 dflt)) = true := by
  decide +kernel

theorem props13_2664 : (graphEndpointDecision (level13.getD 2664 dflt) && connCheck (level13.getD 2664 dflt) &&
    !graphPlanarDecision (level13.getD 2664 dflt)) = true := by
  decide +kernel

theorem props13_2665 : (graphEndpointDecision (level13.getD 2665 dflt) && connCheck (level13.getD 2665 dflt) &&
    !graphPlanarDecision (level13.getD 2665 dflt)) = true := by
  decide +kernel

theorem props13_2666 : (graphEndpointDecision (level13.getD 2666 dflt) && connCheck (level13.getD 2666 dflt) &&
    !graphPlanarDecision (level13.getD 2666 dflt)) = true := by
  decide +kernel

theorem props13_2667 : (graphEndpointDecision (level13.getD 2667 dflt) && connCheck (level13.getD 2667 dflt) &&
    !graphPlanarDecision (level13.getD 2667 dflt)) = true := by
  decide +kernel

theorem props13_2668 : (graphEndpointDecision (level13.getD 2668 dflt) && connCheck (level13.getD 2668 dflt) &&
    !graphPlanarDecision (level13.getD 2668 dflt)) = true := by
  decide +kernel

theorem props13_2669 : (graphEndpointDecision (level13.getD 2669 dflt) && connCheck (level13.getD 2669 dflt) &&
    !graphPlanarDecision (level13.getD 2669 dflt)) = true := by
  decide +kernel

theorem props13_chunk266 : ∀ i ∈ List.range' 2660 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2660 ∨ i = 2661 ∨ i = 2662 ∨ i = 2663 ∨ i = 2664 ∨ i = 2665 ∨ i = 2666 ∨ i = 2667 ∨ i = 2668 ∨ i = 2669 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2660, props13_2661, props13_2662, props13_2663, props13_2664, props13_2665, props13_2666, props13_2667, props13_2668, props13_2669]

end SymPlGH.Paper.Census
