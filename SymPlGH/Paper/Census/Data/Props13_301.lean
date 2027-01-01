module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3010 : (graphEndpointDecision (level13.getD 3010 dflt) && connCheck (level13.getD 3010 dflt) &&
    !graphPlanarDecision (level13.getD 3010 dflt)) = true := by
  decide +kernel

theorem props13_3011 : (graphEndpointDecision (level13.getD 3011 dflt) && connCheck (level13.getD 3011 dflt) &&
    !graphPlanarDecision (level13.getD 3011 dflt)) = true := by
  decide +kernel

theorem props13_3012 : (graphEndpointDecision (level13.getD 3012 dflt) && connCheck (level13.getD 3012 dflt) &&
    !graphPlanarDecision (level13.getD 3012 dflt)) = true := by
  decide +kernel

theorem props13_3013 : (graphEndpointDecision (level13.getD 3013 dflt) && connCheck (level13.getD 3013 dflt) &&
    !graphPlanarDecision (level13.getD 3013 dflt)) = true := by
  decide +kernel

theorem props13_3014 : (graphEndpointDecision (level13.getD 3014 dflt) && connCheck (level13.getD 3014 dflt) &&
    !graphPlanarDecision (level13.getD 3014 dflt)) = true := by
  decide +kernel

theorem props13_3015 : (graphEndpointDecision (level13.getD 3015 dflt) && connCheck (level13.getD 3015 dflt) &&
    !graphPlanarDecision (level13.getD 3015 dflt)) = true := by
  decide +kernel

theorem props13_3016 : (graphEndpointDecision (level13.getD 3016 dflt) && connCheck (level13.getD 3016 dflt) &&
    !graphPlanarDecision (level13.getD 3016 dflt)) = true := by
  decide +kernel

theorem props13_3017 : (graphEndpointDecision (level13.getD 3017 dflt) && connCheck (level13.getD 3017 dflt) &&
    !graphPlanarDecision (level13.getD 3017 dflt)) = true := by
  decide +kernel

theorem props13_3018 : (graphEndpointDecision (level13.getD 3018 dflt) && connCheck (level13.getD 3018 dflt) &&
    !graphPlanarDecision (level13.getD 3018 dflt)) = true := by
  decide +kernel

theorem props13_3019 : (graphEndpointDecision (level13.getD 3019 dflt) && connCheck (level13.getD 3019 dflt) &&
    !graphPlanarDecision (level13.getD 3019 dflt)) = true := by
  decide +kernel

theorem props13_chunk301 : ∀ i ∈ List.range' 3010 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3010 ∨ i = 3011 ∨ i = 3012 ∨ i = 3013 ∨ i = 3014 ∨ i = 3015 ∨ i = 3016 ∨ i = 3017 ∨ i = 3018 ∨ i = 3019 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3010, props13_3011, props13_3012, props13_3013, props13_3014, props13_3015, props13_3016, props13_3017, props13_3018, props13_3019]

end SymPlGH.Paper.Census
