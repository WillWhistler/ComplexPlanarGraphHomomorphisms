module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_60 : (graphEndpointDecision (level13.getD 60 dflt) && connCheck (level13.getD 60 dflt) &&
    !graphPlanarDecision (level13.getD 60 dflt)) = true := by
  decide +kernel

theorem props13_61 : (graphEndpointDecision (level13.getD 61 dflt) && connCheck (level13.getD 61 dflt) &&
    !graphPlanarDecision (level13.getD 61 dflt)) = true := by
  decide +kernel

theorem props13_62 : (graphEndpointDecision (level13.getD 62 dflt) && connCheck (level13.getD 62 dflt) &&
    !graphPlanarDecision (level13.getD 62 dflt)) = true := by
  decide +kernel

theorem props13_63 : (graphEndpointDecision (level13.getD 63 dflt) && connCheck (level13.getD 63 dflt) &&
    !graphPlanarDecision (level13.getD 63 dflt)) = true := by
  decide +kernel

theorem props13_64 : (graphEndpointDecision (level13.getD 64 dflt) && connCheck (level13.getD 64 dflt) &&
    !graphPlanarDecision (level13.getD 64 dflt)) = true := by
  decide +kernel

theorem props13_65 : (graphEndpointDecision (level13.getD 65 dflt) && connCheck (level13.getD 65 dflt) &&
    !graphPlanarDecision (level13.getD 65 dflt)) = true := by
  decide +kernel

theorem props13_66 : (graphEndpointDecision (level13.getD 66 dflt) && connCheck (level13.getD 66 dflt) &&
    !graphPlanarDecision (level13.getD 66 dflt)) = true := by
  decide +kernel

theorem props13_67 : (graphEndpointDecision (level13.getD 67 dflt) && connCheck (level13.getD 67 dflt) &&
    !graphPlanarDecision (level13.getD 67 dflt)) = true := by
  decide +kernel

theorem props13_68 : (graphEndpointDecision (level13.getD 68 dflt) && connCheck (level13.getD 68 dflt) &&
    !graphPlanarDecision (level13.getD 68 dflt)) = true := by
  decide +kernel

theorem props13_69 : (graphEndpointDecision (level13.getD 69 dflt) && connCheck (level13.getD 69 dflt) &&
    !graphPlanarDecision (level13.getD 69 dflt)) = true := by
  decide +kernel

theorem props13_chunk6 : ∀ i ∈ List.range' 60 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_60, props13_61, props13_62, props13_63, props13_64, props13_65, props13_66, props13_67, props13_68, props13_69]

end SymPlGH.Paper.Census
