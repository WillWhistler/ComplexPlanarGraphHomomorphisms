module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3610 : (graphEndpointDecision (level13.getD 3610 dflt) && connCheck (level13.getD 3610 dflt) &&
    !graphPlanarDecision (level13.getD 3610 dflt)) = true := by
  decide +kernel

theorem props13_3611 : (graphEndpointDecision (level13.getD 3611 dflt) && connCheck (level13.getD 3611 dflt) &&
    !graphPlanarDecision (level13.getD 3611 dflt)) = true := by
  decide +kernel

theorem props13_3612 : (graphEndpointDecision (level13.getD 3612 dflt) && connCheck (level13.getD 3612 dflt) &&
    !graphPlanarDecision (level13.getD 3612 dflt)) = true := by
  decide +kernel

theorem props13_3613 : (graphEndpointDecision (level13.getD 3613 dflt) && connCheck (level13.getD 3613 dflt) &&
    !graphPlanarDecision (level13.getD 3613 dflt)) = true := by
  decide +kernel

theorem props13_3614 : (graphEndpointDecision (level13.getD 3614 dflt) && connCheck (level13.getD 3614 dflt) &&
    !graphPlanarDecision (level13.getD 3614 dflt)) = true := by
  decide +kernel

theorem props13_3615 : (graphEndpointDecision (level13.getD 3615 dflt) && connCheck (level13.getD 3615 dflt) &&
    !graphPlanarDecision (level13.getD 3615 dflt)) = true := by
  decide +kernel

theorem props13_3616 : (graphEndpointDecision (level13.getD 3616 dflt) && connCheck (level13.getD 3616 dflt) &&
    !graphPlanarDecision (level13.getD 3616 dflt)) = true := by
  decide +kernel

theorem props13_3617 : (graphEndpointDecision (level13.getD 3617 dflt) && connCheck (level13.getD 3617 dflt) &&
    !graphPlanarDecision (level13.getD 3617 dflt)) = true := by
  decide +kernel

theorem props13_3618 : (graphEndpointDecision (level13.getD 3618 dflt) && connCheck (level13.getD 3618 dflt) &&
    !graphPlanarDecision (level13.getD 3618 dflt)) = true := by
  decide +kernel

theorem props13_3619 : (graphEndpointDecision (level13.getD 3619 dflt) && connCheck (level13.getD 3619 dflt) &&
    !graphPlanarDecision (level13.getD 3619 dflt)) = true := by
  decide +kernel

theorem props13_chunk361 : ∀ i ∈ List.range' 3610 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3610 ∨ i = 3611 ∨ i = 3612 ∨ i = 3613 ∨ i = 3614 ∨ i = 3615 ∨ i = 3616 ∨ i = 3617 ∨ i = 3618 ∨ i = 3619 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3610, props13_3611, props13_3612, props13_3613, props13_3614, props13_3615, props13_3616, props13_3617, props13_3618, props13_3619]

end SymPlGH.Paper.Census
