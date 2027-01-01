module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props11_10 : (graphEndpointDecision (level11.getD 10 dflt) && connCheck (level11.getD 10 dflt) &&
    !graphPlanarDecision (level11.getD 10 dflt)) = true := by
  decide +kernel

theorem props11_11 : (graphEndpointDecision (level11.getD 11 dflt) && connCheck (level11.getD 11 dflt) &&
    !graphPlanarDecision (level11.getD 11 dflt)) = true := by
  decide +kernel

theorem props11_12 : (graphEndpointDecision (level11.getD 12 dflt) && connCheck (level11.getD 12 dflt) &&
    !graphPlanarDecision (level11.getD 12 dflt)) = true := by
  decide +kernel

theorem props11_13 : (graphEndpointDecision (level11.getD 13 dflt) && connCheck (level11.getD 13 dflt) &&
    !graphPlanarDecision (level11.getD 13 dflt)) = true := by
  decide +kernel

theorem props11_14 : (graphEndpointDecision (level11.getD 14 dflt) && connCheck (level11.getD 14 dflt) &&
    !graphPlanarDecision (level11.getD 14 dflt)) = true := by
  decide +kernel

theorem props11_15 : (graphEndpointDecision (level11.getD 15 dflt) && connCheck (level11.getD 15 dflt) &&
    !graphPlanarDecision (level11.getD 15 dflt)) = true := by
  decide +kernel

theorem props11_16 : (graphEndpointDecision (level11.getD 16 dflt) && connCheck (level11.getD 16 dflt) &&
    !graphPlanarDecision (level11.getD 16 dflt)) = true := by
  decide +kernel

theorem props11_17 : (graphEndpointDecision (level11.getD 17 dflt) && connCheck (level11.getD 17 dflt) &&
    !graphPlanarDecision (level11.getD 17 dflt)) = true := by
  decide +kernel

theorem props11_18 : (graphEndpointDecision (level11.getD 18 dflt) && connCheck (level11.getD 18 dflt) &&
    !graphPlanarDecision (level11.getD 18 dflt)) = true := by
  decide +kernel

theorem props11_19 : (graphEndpointDecision (level11.getD 19 dflt) && connCheck (level11.getD 19 dflt) &&
    !graphPlanarDecision (level11.getD 19 dflt)) = true := by
  decide +kernel

theorem props11_chunk1 : ∀ i ∈ List.range' 10 10, (graphEndpointDecision (level11.getD i dflt) && connCheck (level11.getD i dflt) &&
    !graphPlanarDecision (level11.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props11_10, props11_11, props11_12, props11_13, props11_14, props11_15, props11_16, props11_17, props11_18, props11_19]

end SymPlGH.Paper.Census
