module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_770 : (graphEndpointDecision (level13.getD 770 dflt) && connCheck (level13.getD 770 dflt) &&
    !graphPlanarDecision (level13.getD 770 dflt)) = true := by
  decide +kernel

theorem props13_771 : (graphEndpointDecision (level13.getD 771 dflt) && connCheck (level13.getD 771 dflt) &&
    !graphPlanarDecision (level13.getD 771 dflt)) = true := by
  decide +kernel

theorem props13_772 : (graphEndpointDecision (level13.getD 772 dflt) && connCheck (level13.getD 772 dflt) &&
    !graphPlanarDecision (level13.getD 772 dflt)) = true := by
  decide +kernel

theorem props13_773 : (graphEndpointDecision (level13.getD 773 dflt) && connCheck (level13.getD 773 dflt) &&
    !graphPlanarDecision (level13.getD 773 dflt)) = true := by
  decide +kernel

theorem props13_774 : (graphEndpointDecision (level13.getD 774 dflt) && connCheck (level13.getD 774 dflt) &&
    !graphPlanarDecision (level13.getD 774 dflt)) = true := by
  decide +kernel

theorem props13_775 : (graphEndpointDecision (level13.getD 775 dflt) && connCheck (level13.getD 775 dflt) &&
    !graphPlanarDecision (level13.getD 775 dflt)) = true := by
  decide +kernel

theorem props13_776 : (graphEndpointDecision (level13.getD 776 dflt) && connCheck (level13.getD 776 dflt) &&
    !graphPlanarDecision (level13.getD 776 dflt)) = true := by
  decide +kernel

theorem props13_777 : (graphEndpointDecision (level13.getD 777 dflt) && connCheck (level13.getD 777 dflt) &&
    !graphPlanarDecision (level13.getD 777 dflt)) = true := by
  decide +kernel

theorem props13_778 : (graphEndpointDecision (level13.getD 778 dflt) && connCheck (level13.getD 778 dflt) &&
    !graphPlanarDecision (level13.getD 778 dflt)) = true := by
  decide +kernel

theorem props13_779 : (graphEndpointDecision (level13.getD 779 dflt) && connCheck (level13.getD 779 dflt) &&
    !graphPlanarDecision (level13.getD 779 dflt)) = true := by
  decide +kernel

theorem props13_chunk77 : ∀ i ∈ List.range' 770 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 770 ∨ i = 771 ∨ i = 772 ∨ i = 773 ∨ i = 774 ∨ i = 775 ∨ i = 776 ∨ i = 777 ∨ i = 778 ∨ i = 779 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_770, props13_771, props13_772, props13_773, props13_774, props13_775, props13_776, props13_777, props13_778, props13_779]

end SymPlGH.Paper.Census
