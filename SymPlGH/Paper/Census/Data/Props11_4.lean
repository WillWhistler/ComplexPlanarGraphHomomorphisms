module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props11_40 : (graphEndpointDecision (level11.getD 40 dflt) && connCheck (level11.getD 40 dflt) &&
    !graphPlanarDecision (level11.getD 40 dflt)) = true := by
  decide +kernel

theorem props11_41 : (graphEndpointDecision (level11.getD 41 dflt) && connCheck (level11.getD 41 dflt) &&
    !graphPlanarDecision (level11.getD 41 dflt)) = true := by
  decide +kernel

theorem props11_42 : (graphEndpointDecision (level11.getD 42 dflt) && connCheck (level11.getD 42 dflt) &&
    !graphPlanarDecision (level11.getD 42 dflt)) = true := by
  decide +kernel

theorem props11_43 : (graphEndpointDecision (level11.getD 43 dflt) && connCheck (level11.getD 43 dflt) &&
    !graphPlanarDecision (level11.getD 43 dflt)) = true := by
  decide +kernel

theorem props11_44 : (graphEndpointDecision (level11.getD 44 dflt) && connCheck (level11.getD 44 dflt) &&
    !graphPlanarDecision (level11.getD 44 dflt)) = true := by
  decide +kernel

theorem props11_45 : (graphEndpointDecision (level11.getD 45 dflt) && connCheck (level11.getD 45 dflt) &&
    !graphPlanarDecision (level11.getD 45 dflt)) = true := by
  decide +kernel

theorem props11_46 : (graphEndpointDecision (level11.getD 46 dflt) && connCheck (level11.getD 46 dflt) &&
    !graphPlanarDecision (level11.getD 46 dflt)) = true := by
  decide +kernel

theorem props11_47 : (graphEndpointDecision (level11.getD 47 dflt) && connCheck (level11.getD 47 dflt) &&
    !graphPlanarDecision (level11.getD 47 dflt)) = true := by
  decide +kernel

theorem props11_48 : (graphEndpointDecision (level11.getD 48 dflt) && connCheck (level11.getD 48 dflt) &&
    !graphPlanarDecision (level11.getD 48 dflt)) = true := by
  decide +kernel

theorem props11_49 : (graphEndpointDecision (level11.getD 49 dflt) && connCheck (level11.getD 49 dflt) &&
    !graphPlanarDecision (level11.getD 49 dflt)) = true := by
  decide +kernel

theorem props11_chunk4 : ∀ i ∈ List.range' 40 10, (graphEndpointDecision (level11.getD i dflt) && connCheck (level11.getD i dflt) &&
    !graphPlanarDecision (level11.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props11_40, props11_41, props11_42, props11_43, props11_44, props11_45, props11_46, props11_47, props11_48, props11_49]

end SymPlGH.Paper.Census
