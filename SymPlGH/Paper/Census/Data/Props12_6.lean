module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_60 : (graphEndpointDecision (level12.getD 60 dflt) && connCheck (level12.getD 60 dflt) &&
    !graphPlanarDecision (level12.getD 60 dflt)) = true := by
  decide +kernel

theorem props12_61 : (graphEndpointDecision (level12.getD 61 dflt) && connCheck (level12.getD 61 dflt) &&
    !graphPlanarDecision (level12.getD 61 dflt)) = true := by
  decide +kernel

theorem props12_62 : (graphEndpointDecision (level12.getD 62 dflt) && connCheck (level12.getD 62 dflt) &&
    !graphPlanarDecision (level12.getD 62 dflt)) = true := by
  decide +kernel

theorem props12_63 : (graphEndpointDecision (level12.getD 63 dflt) && connCheck (level12.getD 63 dflt) &&
    !graphPlanarDecision (level12.getD 63 dflt)) = true := by
  decide +kernel

theorem props12_64 : (graphEndpointDecision (level12.getD 64 dflt) && connCheck (level12.getD 64 dflt) &&
    !graphPlanarDecision (level12.getD 64 dflt)) = true := by
  decide +kernel

theorem props12_65 : (graphEndpointDecision (level12.getD 65 dflt) && connCheck (level12.getD 65 dflt) &&
    !graphPlanarDecision (level12.getD 65 dflt)) = true := by
  decide +kernel

theorem props12_66 : (graphEndpointDecision (level12.getD 66 dflt) && connCheck (level12.getD 66 dflt) &&
    !graphPlanarDecision (level12.getD 66 dflt)) = true := by
  decide +kernel

theorem props12_67 : (graphEndpointDecision (level12.getD 67 dflt) && connCheck (level12.getD 67 dflt) &&
    !graphPlanarDecision (level12.getD 67 dflt)) = true := by
  decide +kernel

theorem props12_68 : (graphEndpointDecision (level12.getD 68 dflt) && connCheck (level12.getD 68 dflt) &&
    !graphPlanarDecision (level12.getD 68 dflt)) = true := by
  decide +kernel

theorem props12_69 : (graphEndpointDecision (level12.getD 69 dflt) && connCheck (level12.getD 69 dflt) &&
    !graphPlanarDecision (level12.getD 69 dflt)) = true := by
  decide +kernel

theorem props12_chunk6 : ∀ i ∈ List.range' 60 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_60, props12_61, props12_62, props12_63, props12_64, props12_65, props12_66, props12_67, props12_68, props12_69]

end SymPlGH.Paper.Census
