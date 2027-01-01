module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props11_30 : (graphEndpointDecision (level11.getD 30 dflt) && connCheck (level11.getD 30 dflt) &&
    !graphPlanarDecision (level11.getD 30 dflt)) = true := by
  decide +kernel

theorem props11_31 : (graphEndpointDecision (level11.getD 31 dflt) && connCheck (level11.getD 31 dflt) &&
    !graphPlanarDecision (level11.getD 31 dflt)) = true := by
  decide +kernel

theorem props11_32 : (graphEndpointDecision (level11.getD 32 dflt) && connCheck (level11.getD 32 dflt) &&
    !graphPlanarDecision (level11.getD 32 dflt)) = true := by
  decide +kernel

theorem props11_33 : (graphEndpointDecision (level11.getD 33 dflt) && connCheck (level11.getD 33 dflt) &&
    !graphPlanarDecision (level11.getD 33 dflt)) = true := by
  decide +kernel

theorem props11_34 : (graphEndpointDecision (level11.getD 34 dflt) && connCheck (level11.getD 34 dflt) &&
    !graphPlanarDecision (level11.getD 34 dflt)) = true := by
  decide +kernel

theorem props11_35 : (graphEndpointDecision (level11.getD 35 dflt) && connCheck (level11.getD 35 dflt) &&
    !graphPlanarDecision (level11.getD 35 dflt)) = true := by
  decide +kernel

theorem props11_36 : (graphEndpointDecision (level11.getD 36 dflt) && connCheck (level11.getD 36 dflt) &&
    !graphPlanarDecision (level11.getD 36 dflt)) = true := by
  decide +kernel

theorem props11_37 : (graphEndpointDecision (level11.getD 37 dflt) && connCheck (level11.getD 37 dflt) &&
    !graphPlanarDecision (level11.getD 37 dflt)) = true := by
  decide +kernel

theorem props11_38 : (graphEndpointDecision (level11.getD 38 dflt) && connCheck (level11.getD 38 dflt) &&
    !graphPlanarDecision (level11.getD 38 dflt)) = true := by
  decide +kernel

theorem props11_39 : (graphEndpointDecision (level11.getD 39 dflt) && connCheck (level11.getD 39 dflt) &&
    !graphPlanarDecision (level11.getD 39 dflt)) = true := by
  decide +kernel

theorem props11_chunk3 : ∀ i ∈ List.range' 30 10, (graphEndpointDecision (level11.getD i dflt) && connCheck (level11.getD i dflt) &&
    !graphPlanarDecision (level11.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props11_30, props11_31, props11_32, props11_33, props11_34, props11_35, props11_36, props11_37, props11_38, props11_39]

end SymPlGH.Paper.Census
