module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3030 : (graphEndpointDecision (level13.getD 3030 dflt) && connCheck (level13.getD 3030 dflt) &&
    !graphPlanarDecision (level13.getD 3030 dflt)) = true := by
  decide +kernel

theorem props13_3031 : (graphEndpointDecision (level13.getD 3031 dflt) && connCheck (level13.getD 3031 dflt) &&
    !graphPlanarDecision (level13.getD 3031 dflt)) = true := by
  decide +kernel

theorem props13_3032 : (graphEndpointDecision (level13.getD 3032 dflt) && connCheck (level13.getD 3032 dflt) &&
    !graphPlanarDecision (level13.getD 3032 dflt)) = true := by
  decide +kernel

theorem props13_3033 : (graphEndpointDecision (level13.getD 3033 dflt) && connCheck (level13.getD 3033 dflt) &&
    !graphPlanarDecision (level13.getD 3033 dflt)) = true := by
  decide +kernel

theorem props13_3034 : (graphEndpointDecision (level13.getD 3034 dflt) && connCheck (level13.getD 3034 dflt) &&
    !graphPlanarDecision (level13.getD 3034 dflt)) = true := by
  decide +kernel

theorem props13_3035 : (graphEndpointDecision (level13.getD 3035 dflt) && connCheck (level13.getD 3035 dflt) &&
    !graphPlanarDecision (level13.getD 3035 dflt)) = true := by
  decide +kernel

theorem props13_3036 : (graphEndpointDecision (level13.getD 3036 dflt) && connCheck (level13.getD 3036 dflt) &&
    !graphPlanarDecision (level13.getD 3036 dflt)) = true := by
  decide +kernel

theorem props13_3037 : (graphEndpointDecision (level13.getD 3037 dflt) && connCheck (level13.getD 3037 dflt) &&
    !graphPlanarDecision (level13.getD 3037 dflt)) = true := by
  decide +kernel

theorem props13_3038 : (graphEndpointDecision (level13.getD 3038 dflt) && connCheck (level13.getD 3038 dflt) &&
    !graphPlanarDecision (level13.getD 3038 dflt)) = true := by
  decide +kernel

theorem props13_3039 : (graphEndpointDecision (level13.getD 3039 dflt) && connCheck (level13.getD 3039 dflt) &&
    !graphPlanarDecision (level13.getD 3039 dflt)) = true := by
  decide +kernel

theorem props13_chunk303 : ∀ i ∈ List.range' 3030 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3030 ∨ i = 3031 ∨ i = 3032 ∨ i = 3033 ∨ i = 3034 ∨ i = 3035 ∨ i = 3036 ∨ i = 3037 ∨ i = 3038 ∨ i = 3039 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3030, props13_3031, props13_3032, props13_3033, props13_3034, props13_3035, props13_3036, props13_3037, props13_3038, props13_3039]

end SymPlGH.Paper.Census
