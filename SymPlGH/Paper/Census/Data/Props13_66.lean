module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_660 : (graphEndpointDecision (level13.getD 660 dflt) && connCheck (level13.getD 660 dflt) &&
    !graphPlanarDecision (level13.getD 660 dflt)) = true := by
  decide +kernel

theorem props13_661 : (graphEndpointDecision (level13.getD 661 dflt) && connCheck (level13.getD 661 dflt) &&
    !graphPlanarDecision (level13.getD 661 dflt)) = true := by
  decide +kernel

theorem props13_662 : (graphEndpointDecision (level13.getD 662 dflt) && connCheck (level13.getD 662 dflt) &&
    !graphPlanarDecision (level13.getD 662 dflt)) = true := by
  decide +kernel

theorem props13_663 : (graphEndpointDecision (level13.getD 663 dflt) && connCheck (level13.getD 663 dflt) &&
    !graphPlanarDecision (level13.getD 663 dflt)) = true := by
  decide +kernel

theorem props13_664 : (graphEndpointDecision (level13.getD 664 dflt) && connCheck (level13.getD 664 dflt) &&
    !graphPlanarDecision (level13.getD 664 dflt)) = true := by
  decide +kernel

theorem props13_665 : (graphEndpointDecision (level13.getD 665 dflt) && connCheck (level13.getD 665 dflt) &&
    !graphPlanarDecision (level13.getD 665 dflt)) = true := by
  decide +kernel

theorem props13_666 : (graphEndpointDecision (level13.getD 666 dflt) && connCheck (level13.getD 666 dflt) &&
    !graphPlanarDecision (level13.getD 666 dflt)) = true := by
  decide +kernel

theorem props13_667 : (graphEndpointDecision (level13.getD 667 dflt) && connCheck (level13.getD 667 dflt) &&
    !graphPlanarDecision (level13.getD 667 dflt)) = true := by
  decide +kernel

theorem props13_668 : (graphEndpointDecision (level13.getD 668 dflt) && connCheck (level13.getD 668 dflt) &&
    !graphPlanarDecision (level13.getD 668 dflt)) = true := by
  decide +kernel

theorem props13_669 : (graphEndpointDecision (level13.getD 669 dflt) && connCheck (level13.getD 669 dflt) &&
    !graphPlanarDecision (level13.getD 669 dflt)) = true := by
  decide +kernel

theorem props13_chunk66 : ∀ i ∈ List.range' 660 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 660 ∨ i = 661 ∨ i = 662 ∨ i = 663 ∨ i = 664 ∨ i = 665 ∨ i = 666 ∨ i = 667 ∨ i = 668 ∨ i = 669 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_660, props13_661, props13_662, props13_663, props13_664, props13_665, props13_666, props13_667, props13_668, props13_669]

end SymPlGH.Paper.Census
