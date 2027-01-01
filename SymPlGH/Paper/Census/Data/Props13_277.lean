module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2770 : (graphEndpointDecision (level13.getD 2770 dflt) && connCheck (level13.getD 2770 dflt) &&
    !graphPlanarDecision (level13.getD 2770 dflt)) = true := by
  decide +kernel

theorem props13_2771 : (graphEndpointDecision (level13.getD 2771 dflt) && connCheck (level13.getD 2771 dflt) &&
    !graphPlanarDecision (level13.getD 2771 dflt)) = true := by
  decide +kernel

theorem props13_2772 : (graphEndpointDecision (level13.getD 2772 dflt) && connCheck (level13.getD 2772 dflt) &&
    !graphPlanarDecision (level13.getD 2772 dflt)) = true := by
  decide +kernel

theorem props13_2773 : (graphEndpointDecision (level13.getD 2773 dflt) && connCheck (level13.getD 2773 dflt) &&
    !graphPlanarDecision (level13.getD 2773 dflt)) = true := by
  decide +kernel

theorem props13_2774 : (graphEndpointDecision (level13.getD 2774 dflt) && connCheck (level13.getD 2774 dflt) &&
    !graphPlanarDecision (level13.getD 2774 dflt)) = true := by
  decide +kernel

theorem props13_2775 : (graphEndpointDecision (level13.getD 2775 dflt) && connCheck (level13.getD 2775 dflt) &&
    !graphPlanarDecision (level13.getD 2775 dflt)) = true := by
  decide +kernel

theorem props13_2776 : (graphEndpointDecision (level13.getD 2776 dflt) && connCheck (level13.getD 2776 dflt) &&
    !graphPlanarDecision (level13.getD 2776 dflt)) = true := by
  decide +kernel

theorem props13_2777 : (graphEndpointDecision (level13.getD 2777 dflt) && connCheck (level13.getD 2777 dflt) &&
    !graphPlanarDecision (level13.getD 2777 dflt)) = true := by
  decide +kernel

theorem props13_2778 : (graphEndpointDecision (level13.getD 2778 dflt) && connCheck (level13.getD 2778 dflt) &&
    !graphPlanarDecision (level13.getD 2778 dflt)) = true := by
  decide +kernel

theorem props13_2779 : (graphEndpointDecision (level13.getD 2779 dflt) && connCheck (level13.getD 2779 dflt) &&
    !graphPlanarDecision (level13.getD 2779 dflt)) = true := by
  decide +kernel

theorem props13_chunk277 : ∀ i ∈ List.range' 2770 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2770 ∨ i = 2771 ∨ i = 2772 ∨ i = 2773 ∨ i = 2774 ∨ i = 2775 ∨ i = 2776 ∨ i = 2777 ∨ i = 2778 ∨ i = 2779 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2770, props13_2771, props13_2772, props13_2773, props13_2774, props13_2775, props13_2776, props13_2777, props13_2778, props13_2779]

end SymPlGH.Paper.Census
