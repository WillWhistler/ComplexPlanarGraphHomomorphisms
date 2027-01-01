module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3040 : (graphEndpointDecision (level13.getD 3040 dflt) && connCheck (level13.getD 3040 dflt) &&
    !graphPlanarDecision (level13.getD 3040 dflt)) = true := by
  decide +kernel

theorem props13_3041 : (graphEndpointDecision (level13.getD 3041 dflt) && connCheck (level13.getD 3041 dflt) &&
    !graphPlanarDecision (level13.getD 3041 dflt)) = true := by
  decide +kernel

theorem props13_3042 : (graphEndpointDecision (level13.getD 3042 dflt) && connCheck (level13.getD 3042 dflt) &&
    !graphPlanarDecision (level13.getD 3042 dflt)) = true := by
  decide +kernel

theorem props13_3043 : (graphEndpointDecision (level13.getD 3043 dflt) && connCheck (level13.getD 3043 dflt) &&
    !graphPlanarDecision (level13.getD 3043 dflt)) = true := by
  decide +kernel

theorem props13_3044 : (graphEndpointDecision (level13.getD 3044 dflt) && connCheck (level13.getD 3044 dflt) &&
    !graphPlanarDecision (level13.getD 3044 dflt)) = true := by
  decide +kernel

theorem props13_3045 : (graphEndpointDecision (level13.getD 3045 dflt) && connCheck (level13.getD 3045 dflt) &&
    !graphPlanarDecision (level13.getD 3045 dflt)) = true := by
  decide +kernel

theorem props13_3046 : (graphEndpointDecision (level13.getD 3046 dflt) && connCheck (level13.getD 3046 dflt) &&
    !graphPlanarDecision (level13.getD 3046 dflt)) = true := by
  decide +kernel

theorem props13_3047 : (graphEndpointDecision (level13.getD 3047 dflt) && connCheck (level13.getD 3047 dflt) &&
    !graphPlanarDecision (level13.getD 3047 dflt)) = true := by
  decide +kernel

theorem props13_3048 : (graphEndpointDecision (level13.getD 3048 dflt) && connCheck (level13.getD 3048 dflt) &&
    !graphPlanarDecision (level13.getD 3048 dflt)) = true := by
  decide +kernel

theorem props13_3049 : (graphEndpointDecision (level13.getD 3049 dflt) && connCheck (level13.getD 3049 dflt) &&
    !graphPlanarDecision (level13.getD 3049 dflt)) = true := by
  decide +kernel

theorem props13_chunk304 : ∀ i ∈ List.range' 3040 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3040 ∨ i = 3041 ∨ i = 3042 ∨ i = 3043 ∨ i = 3044 ∨ i = 3045 ∨ i = 3046 ∨ i = 3047 ∨ i = 3048 ∨ i = 3049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3040, props13_3041, props13_3042, props13_3043, props13_3044, props13_3045, props13_3046, props13_3047, props13_3048, props13_3049]

end SymPlGH.Paper.Census
