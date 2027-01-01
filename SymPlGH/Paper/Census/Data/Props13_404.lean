module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4040 : (graphEndpointDecision (level13.getD 4040 dflt) && connCheck (level13.getD 4040 dflt) &&
    !graphPlanarDecision (level13.getD 4040 dflt)) = true := by
  decide +kernel

theorem props13_4041 : (graphEndpointDecision (level13.getD 4041 dflt) && connCheck (level13.getD 4041 dflt) &&
    !graphPlanarDecision (level13.getD 4041 dflt)) = true := by
  decide +kernel

theorem props13_4042 : (graphEndpointDecision (level13.getD 4042 dflt) && connCheck (level13.getD 4042 dflt) &&
    !graphPlanarDecision (level13.getD 4042 dflt)) = true := by
  decide +kernel

theorem props13_4043 : (graphEndpointDecision (level13.getD 4043 dflt) && connCheck (level13.getD 4043 dflt) &&
    !graphPlanarDecision (level13.getD 4043 dflt)) = true := by
  decide +kernel

theorem props13_4044 : (graphEndpointDecision (level13.getD 4044 dflt) && connCheck (level13.getD 4044 dflt) &&
    !graphPlanarDecision (level13.getD 4044 dflt)) = true := by
  decide +kernel

theorem props13_4045 : (graphEndpointDecision (level13.getD 4045 dflt) && connCheck (level13.getD 4045 dflt) &&
    !graphPlanarDecision (level13.getD 4045 dflt)) = true := by
  decide +kernel

theorem props13_4046 : (graphEndpointDecision (level13.getD 4046 dflt) && connCheck (level13.getD 4046 dflt) &&
    !graphPlanarDecision (level13.getD 4046 dflt)) = true := by
  decide +kernel

theorem props13_4047 : (graphEndpointDecision (level13.getD 4047 dflt) && connCheck (level13.getD 4047 dflt) &&
    !graphPlanarDecision (level13.getD 4047 dflt)) = true := by
  decide +kernel

theorem props13_4048 : (graphEndpointDecision (level13.getD 4048 dflt) && connCheck (level13.getD 4048 dflt) &&
    !graphPlanarDecision (level13.getD 4048 dflt)) = true := by
  decide +kernel

theorem props13_4049 : (graphEndpointDecision (level13.getD 4049 dflt) && connCheck (level13.getD 4049 dflt) &&
    !graphPlanarDecision (level13.getD 4049 dflt)) = true := by
  decide +kernel

theorem props13_chunk404 : ∀ i ∈ List.range' 4040 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4040 ∨ i = 4041 ∨ i = 4042 ∨ i = 4043 ∨ i = 4044 ∨ i = 4045 ∨ i = 4046 ∨ i = 4047 ∨ i = 4048 ∨ i = 4049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4040, props13_4041, props13_4042, props13_4043, props13_4044, props13_4045, props13_4046, props13_4047, props13_4048, props13_4049]

end SymPlGH.Paper.Census
