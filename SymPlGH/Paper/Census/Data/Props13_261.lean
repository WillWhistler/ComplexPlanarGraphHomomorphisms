module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2610 : (graphEndpointDecision (level13.getD 2610 dflt) && connCheck (level13.getD 2610 dflt) &&
    !graphPlanarDecision (level13.getD 2610 dflt)) = true := by
  decide +kernel

theorem props13_2611 : (graphEndpointDecision (level13.getD 2611 dflt) && connCheck (level13.getD 2611 dflt) &&
    !graphPlanarDecision (level13.getD 2611 dflt)) = true := by
  decide +kernel

theorem props13_2612 : (graphEndpointDecision (level13.getD 2612 dflt) && connCheck (level13.getD 2612 dflt) &&
    !graphPlanarDecision (level13.getD 2612 dflt)) = true := by
  decide +kernel

theorem props13_2613 : (graphEndpointDecision (level13.getD 2613 dflt) && connCheck (level13.getD 2613 dflt) &&
    !graphPlanarDecision (level13.getD 2613 dflt)) = true := by
  decide +kernel

theorem props13_2614 : (graphEndpointDecision (level13.getD 2614 dflt) && connCheck (level13.getD 2614 dflt) &&
    !graphPlanarDecision (level13.getD 2614 dflt)) = true := by
  decide +kernel

theorem props13_2615 : (graphEndpointDecision (level13.getD 2615 dflt) && connCheck (level13.getD 2615 dflt) &&
    !graphPlanarDecision (level13.getD 2615 dflt)) = true := by
  decide +kernel

theorem props13_2616 : (graphEndpointDecision (level13.getD 2616 dflt) && connCheck (level13.getD 2616 dflt) &&
    !graphPlanarDecision (level13.getD 2616 dflt)) = true := by
  decide +kernel

theorem props13_2617 : (graphEndpointDecision (level13.getD 2617 dflt) && connCheck (level13.getD 2617 dflt) &&
    !graphPlanarDecision (level13.getD 2617 dflt)) = true := by
  decide +kernel

theorem props13_2618 : (graphEndpointDecision (level13.getD 2618 dflt) && connCheck (level13.getD 2618 dflt) &&
    !graphPlanarDecision (level13.getD 2618 dflt)) = true := by
  decide +kernel

theorem props13_2619 : (graphEndpointDecision (level13.getD 2619 dflt) && connCheck (level13.getD 2619 dflt) &&
    !graphPlanarDecision (level13.getD 2619 dflt)) = true := by
  decide +kernel

theorem props13_chunk261 : ∀ i ∈ List.range' 2610 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2610 ∨ i = 2611 ∨ i = 2612 ∨ i = 2613 ∨ i = 2614 ∨ i = 2615 ∨ i = 2616 ∨ i = 2617 ∨ i = 2618 ∨ i = 2619 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2610, props13_2611, props13_2612, props13_2613, props13_2614, props13_2615, props13_2616, props13_2617, props13_2618, props13_2619]

end SymPlGH.Paper.Census
