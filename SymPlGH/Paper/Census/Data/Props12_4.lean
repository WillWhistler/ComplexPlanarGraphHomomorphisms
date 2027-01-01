module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_40 : (graphEndpointDecision (level12.getD 40 dflt) && connCheck (level12.getD 40 dflt) &&
    !graphPlanarDecision (level12.getD 40 dflt)) = true := by
  decide +kernel

theorem props12_41 : (graphEndpointDecision (level12.getD 41 dflt) && connCheck (level12.getD 41 dflt) &&
    !graphPlanarDecision (level12.getD 41 dflt)) = true := by
  decide +kernel

theorem props12_42 : (graphEndpointDecision (level12.getD 42 dflt) && connCheck (level12.getD 42 dflt) &&
    !graphPlanarDecision (level12.getD 42 dflt)) = true := by
  decide +kernel

theorem props12_43 : (graphEndpointDecision (level12.getD 43 dflt) && connCheck (level12.getD 43 dflt) &&
    !graphPlanarDecision (level12.getD 43 dflt)) = true := by
  decide +kernel

theorem props12_44 : (graphEndpointDecision (level12.getD 44 dflt) && connCheck (level12.getD 44 dflt) &&
    !graphPlanarDecision (level12.getD 44 dflt)) = true := by
  decide +kernel

theorem props12_45 : (graphEndpointDecision (level12.getD 45 dflt) && connCheck (level12.getD 45 dflt) &&
    !graphPlanarDecision (level12.getD 45 dflt)) = true := by
  decide +kernel

theorem props12_46 : (graphEndpointDecision (level12.getD 46 dflt) && connCheck (level12.getD 46 dflt) &&
    !graphPlanarDecision (level12.getD 46 dflt)) = true := by
  decide +kernel

theorem props12_47 : (graphEndpointDecision (level12.getD 47 dflt) && connCheck (level12.getD 47 dflt) &&
    !graphPlanarDecision (level12.getD 47 dflt)) = true := by
  decide +kernel

theorem props12_48 : (graphEndpointDecision (level12.getD 48 dflt) && connCheck (level12.getD 48 dflt) &&
    !graphPlanarDecision (level12.getD 48 dflt)) = true := by
  decide +kernel

theorem props12_49 : (graphEndpointDecision (level12.getD 49 dflt) && connCheck (level12.getD 49 dflt) &&
    !graphPlanarDecision (level12.getD 49 dflt)) = true := by
  decide +kernel

theorem props12_chunk4 : ∀ i ∈ List.range' 40 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_40, props12_41, props12_42, props12_43, props12_44, props12_45, props12_46, props12_47, props12_48, props12_49]

end SymPlGH.Paper.Census
