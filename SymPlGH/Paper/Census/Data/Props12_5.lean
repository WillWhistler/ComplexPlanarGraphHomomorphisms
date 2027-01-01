module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_50 : (graphEndpointDecision (level12.getD 50 dflt) && connCheck (level12.getD 50 dflt) &&
    !graphPlanarDecision (level12.getD 50 dflt)) = true := by
  decide +kernel

theorem props12_51 : (graphEndpointDecision (level12.getD 51 dflt) && connCheck (level12.getD 51 dflt) &&
    !graphPlanarDecision (level12.getD 51 dflt)) = true := by
  decide +kernel

theorem props12_52 : (graphEndpointDecision (level12.getD 52 dflt) && connCheck (level12.getD 52 dflt) &&
    !graphPlanarDecision (level12.getD 52 dflt)) = true := by
  decide +kernel

theorem props12_53 : (graphEndpointDecision (level12.getD 53 dflt) && connCheck (level12.getD 53 dflt) &&
    !graphPlanarDecision (level12.getD 53 dflt)) = true := by
  decide +kernel

theorem props12_54 : (graphEndpointDecision (level12.getD 54 dflt) && connCheck (level12.getD 54 dflt) &&
    !graphPlanarDecision (level12.getD 54 dflt)) = true := by
  decide +kernel

theorem props12_55 : (graphEndpointDecision (level12.getD 55 dflt) && connCheck (level12.getD 55 dflt) &&
    !graphPlanarDecision (level12.getD 55 dflt)) = true := by
  decide +kernel

theorem props12_56 : (graphEndpointDecision (level12.getD 56 dflt) && connCheck (level12.getD 56 dflt) &&
    !graphPlanarDecision (level12.getD 56 dflt)) = true := by
  decide +kernel

theorem props12_57 : (graphEndpointDecision (level12.getD 57 dflt) && connCheck (level12.getD 57 dflt) &&
    !graphPlanarDecision (level12.getD 57 dflt)) = true := by
  decide +kernel

theorem props12_58 : (graphEndpointDecision (level12.getD 58 dflt) && connCheck (level12.getD 58 dflt) &&
    !graphPlanarDecision (level12.getD 58 dflt)) = true := by
  decide +kernel

theorem props12_59 : (graphEndpointDecision (level12.getD 59 dflt) && connCheck (level12.getD 59 dflt) &&
    !graphPlanarDecision (level12.getD 59 dflt)) = true := by
  decide +kernel

theorem props12_chunk5 : ∀ i ∈ List.range' 50 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_50, props12_51, props12_52, props12_53, props12_54, props12_55, props12_56, props12_57, props12_58, props12_59]

end SymPlGH.Paper.Census
