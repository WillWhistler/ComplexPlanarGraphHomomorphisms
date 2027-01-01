module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1010 : (graphEndpointDecision (level13.getD 1010 dflt) && connCheck (level13.getD 1010 dflt) &&
    !graphPlanarDecision (level13.getD 1010 dflt)) = true := by
  decide +kernel

theorem props13_1011 : (graphEndpointDecision (level13.getD 1011 dflt) && connCheck (level13.getD 1011 dflt) &&
    !graphPlanarDecision (level13.getD 1011 dflt)) = true := by
  decide +kernel

theorem props13_1012 : (graphEndpointDecision (level13.getD 1012 dflt) && connCheck (level13.getD 1012 dflt) &&
    !graphPlanarDecision (level13.getD 1012 dflt)) = true := by
  decide +kernel

theorem props13_1013 : (graphEndpointDecision (level13.getD 1013 dflt) && connCheck (level13.getD 1013 dflt) &&
    !graphPlanarDecision (level13.getD 1013 dflt)) = true := by
  decide +kernel

theorem props13_1014 : (graphEndpointDecision (level13.getD 1014 dflt) && connCheck (level13.getD 1014 dflt) &&
    !graphPlanarDecision (level13.getD 1014 dflt)) = true := by
  decide +kernel

theorem props13_1015 : (graphEndpointDecision (level13.getD 1015 dflt) && connCheck (level13.getD 1015 dflt) &&
    !graphPlanarDecision (level13.getD 1015 dflt)) = true := by
  decide +kernel

theorem props13_1016 : (graphEndpointDecision (level13.getD 1016 dflt) && connCheck (level13.getD 1016 dflt) &&
    !graphPlanarDecision (level13.getD 1016 dflt)) = true := by
  decide +kernel

theorem props13_1017 : (graphEndpointDecision (level13.getD 1017 dflt) && connCheck (level13.getD 1017 dflt) &&
    !graphPlanarDecision (level13.getD 1017 dflt)) = true := by
  decide +kernel

theorem props13_1018 : (graphEndpointDecision (level13.getD 1018 dflt) && connCheck (level13.getD 1018 dflt) &&
    !graphPlanarDecision (level13.getD 1018 dflt)) = true := by
  decide +kernel

theorem props13_1019 : (graphEndpointDecision (level13.getD 1019 dflt) && connCheck (level13.getD 1019 dflt) &&
    !graphPlanarDecision (level13.getD 1019 dflt)) = true := by
  decide +kernel

theorem props13_chunk101 : ∀ i ∈ List.range' 1010 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1010 ∨ i = 1011 ∨ i = 1012 ∨ i = 1013 ∨ i = 1014 ∨ i = 1015 ∨ i = 1016 ∨ i = 1017 ∨ i = 1018 ∨ i = 1019 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1010, props13_1011, props13_1012, props13_1013, props13_1014, props13_1015, props13_1016, props13_1017, props13_1018, props13_1019]

end SymPlGH.Paper.Census
