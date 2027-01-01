module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props11_20 : (graphEndpointDecision (level11.getD 20 dflt) && connCheck (level11.getD 20 dflt) &&
    !graphPlanarDecision (level11.getD 20 dflt)) = true := by
  decide +kernel

theorem props11_21 : (graphEndpointDecision (level11.getD 21 dflt) && connCheck (level11.getD 21 dflt) &&
    !graphPlanarDecision (level11.getD 21 dflt)) = true := by
  decide +kernel

theorem props11_22 : (graphEndpointDecision (level11.getD 22 dflt) && connCheck (level11.getD 22 dflt) &&
    !graphPlanarDecision (level11.getD 22 dflt)) = true := by
  decide +kernel

theorem props11_23 : (graphEndpointDecision (level11.getD 23 dflt) && connCheck (level11.getD 23 dflt) &&
    !graphPlanarDecision (level11.getD 23 dflt)) = true := by
  decide +kernel

theorem props11_24 : (graphEndpointDecision (level11.getD 24 dflt) && connCheck (level11.getD 24 dflt) &&
    !graphPlanarDecision (level11.getD 24 dflt)) = true := by
  decide +kernel

theorem props11_25 : (graphEndpointDecision (level11.getD 25 dflt) && connCheck (level11.getD 25 dflt) &&
    !graphPlanarDecision (level11.getD 25 dflt)) = true := by
  decide +kernel

theorem props11_26 : (graphEndpointDecision (level11.getD 26 dflt) && connCheck (level11.getD 26 dflt) &&
    !graphPlanarDecision (level11.getD 26 dflt)) = true := by
  decide +kernel

theorem props11_27 : (graphEndpointDecision (level11.getD 27 dflt) && connCheck (level11.getD 27 dflt) &&
    !graphPlanarDecision (level11.getD 27 dflt)) = true := by
  decide +kernel

theorem props11_28 : (graphEndpointDecision (level11.getD 28 dflt) && connCheck (level11.getD 28 dflt) &&
    !graphPlanarDecision (level11.getD 28 dflt)) = true := by
  decide +kernel

theorem props11_29 : (graphEndpointDecision (level11.getD 29 dflt) && connCheck (level11.getD 29 dflt) &&
    !graphPlanarDecision (level11.getD 29 dflt)) = true := by
  decide +kernel

theorem props11_chunk2 : ∀ i ∈ List.range' 20 10, (graphEndpointDecision (level11.getD i dflt) && connCheck (level11.getD i dflt) &&
    !graphPlanarDecision (level11.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props11_20, props11_21, props11_22, props11_23, props11_24, props11_25, props11_26, props11_27, props11_28, props11_29]

end SymPlGH.Paper.Census
