module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_870 : (graphEndpointDecision (level13.getD 870 dflt) && connCheck (level13.getD 870 dflt) &&
    !graphPlanarDecision (level13.getD 870 dflt)) = true := by
  decide +kernel

theorem props13_871 : (graphEndpointDecision (level13.getD 871 dflt) && connCheck (level13.getD 871 dflt) &&
    !graphPlanarDecision (level13.getD 871 dflt)) = true := by
  decide +kernel

theorem props13_872 : (graphEndpointDecision (level13.getD 872 dflt) && connCheck (level13.getD 872 dflt) &&
    !graphPlanarDecision (level13.getD 872 dflt)) = true := by
  decide +kernel

theorem props13_873 : (graphEndpointDecision (level13.getD 873 dflt) && connCheck (level13.getD 873 dflt) &&
    !graphPlanarDecision (level13.getD 873 dflt)) = true := by
  decide +kernel

theorem props13_874 : (graphEndpointDecision (level13.getD 874 dflt) && connCheck (level13.getD 874 dflt) &&
    !graphPlanarDecision (level13.getD 874 dflt)) = true := by
  decide +kernel

theorem props13_875 : (graphEndpointDecision (level13.getD 875 dflt) && connCheck (level13.getD 875 dflt) &&
    !graphPlanarDecision (level13.getD 875 dflt)) = true := by
  decide +kernel

theorem props13_876 : (graphEndpointDecision (level13.getD 876 dflt) && connCheck (level13.getD 876 dflt) &&
    !graphPlanarDecision (level13.getD 876 dflt)) = true := by
  decide +kernel

theorem props13_877 : (graphEndpointDecision (level13.getD 877 dflt) && connCheck (level13.getD 877 dflt) &&
    !graphPlanarDecision (level13.getD 877 dflt)) = true := by
  decide +kernel

theorem props13_878 : (graphEndpointDecision (level13.getD 878 dflt) && connCheck (level13.getD 878 dflt) &&
    !graphPlanarDecision (level13.getD 878 dflt)) = true := by
  decide +kernel

theorem props13_879 : (graphEndpointDecision (level13.getD 879 dflt) && connCheck (level13.getD 879 dflt) &&
    !graphPlanarDecision (level13.getD 879 dflt)) = true := by
  decide +kernel

theorem props13_chunk87 : ∀ i ∈ List.range' 870 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 870 ∨ i = 871 ∨ i = 872 ∨ i = 873 ∨ i = 874 ∨ i = 875 ∨ i = 876 ∨ i = 877 ∨ i = 878 ∨ i = 879 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_870, props13_871, props13_872, props13_873, props13_874, props13_875, props13_876, props13_877, props13_878, props13_879]

end SymPlGH.Paper.Census
