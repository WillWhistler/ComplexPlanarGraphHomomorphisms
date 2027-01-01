module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3850 : (graphEndpointDecision (level13.getD 3850 dflt) && connCheck (level13.getD 3850 dflt) &&
    !graphPlanarDecision (level13.getD 3850 dflt)) = true := by
  decide +kernel

theorem props13_3851 : (graphEndpointDecision (level13.getD 3851 dflt) && connCheck (level13.getD 3851 dflt) &&
    !graphPlanarDecision (level13.getD 3851 dflt)) = true := by
  decide +kernel

theorem props13_3852 : (graphEndpointDecision (level13.getD 3852 dflt) && connCheck (level13.getD 3852 dflt) &&
    !graphPlanarDecision (level13.getD 3852 dflt)) = true := by
  decide +kernel

theorem props13_3853 : (graphEndpointDecision (level13.getD 3853 dflt) && connCheck (level13.getD 3853 dflt) &&
    !graphPlanarDecision (level13.getD 3853 dflt)) = true := by
  decide +kernel

theorem props13_3854 : (graphEndpointDecision (level13.getD 3854 dflt) && connCheck (level13.getD 3854 dflt) &&
    !graphPlanarDecision (level13.getD 3854 dflt)) = true := by
  decide +kernel

theorem props13_3855 : (graphEndpointDecision (level13.getD 3855 dflt) && connCheck (level13.getD 3855 dflt) &&
    !graphPlanarDecision (level13.getD 3855 dflt)) = true := by
  decide +kernel

theorem props13_3856 : (graphEndpointDecision (level13.getD 3856 dflt) && connCheck (level13.getD 3856 dflt) &&
    !graphPlanarDecision (level13.getD 3856 dflt)) = true := by
  decide +kernel

theorem props13_3857 : (graphEndpointDecision (level13.getD 3857 dflt) && connCheck (level13.getD 3857 dflt) &&
    !graphPlanarDecision (level13.getD 3857 dflt)) = true := by
  decide +kernel

theorem props13_3858 : (graphEndpointDecision (level13.getD 3858 dflt) && connCheck (level13.getD 3858 dflt) &&
    !graphPlanarDecision (level13.getD 3858 dflt)) = true := by
  decide +kernel

theorem props13_3859 : (graphEndpointDecision (level13.getD 3859 dflt) && connCheck (level13.getD 3859 dflt) &&
    !graphPlanarDecision (level13.getD 3859 dflt)) = true := by
  decide +kernel

theorem props13_chunk385 : ∀ i ∈ List.range' 3850 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3850 ∨ i = 3851 ∨ i = 3852 ∨ i = 3853 ∨ i = 3854 ∨ i = 3855 ∨ i = 3856 ∨ i = 3857 ∨ i = 3858 ∨ i = 3859 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3850, props13_3851, props13_3852, props13_3853, props13_3854, props13_3855, props13_3856, props13_3857, props13_3858, props13_3859]

end SymPlGH.Paper.Census
