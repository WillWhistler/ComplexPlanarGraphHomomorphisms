module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3070 : (graphEndpointDecision (level13.getD 3070 dflt) && connCheck (level13.getD 3070 dflt) &&
    !graphPlanarDecision (level13.getD 3070 dflt)) = true := by
  decide +kernel

theorem props13_3071 : (graphEndpointDecision (level13.getD 3071 dflt) && connCheck (level13.getD 3071 dflt) &&
    !graphPlanarDecision (level13.getD 3071 dflt)) = true := by
  decide +kernel

theorem props13_3072 : (graphEndpointDecision (level13.getD 3072 dflt) && connCheck (level13.getD 3072 dflt) &&
    !graphPlanarDecision (level13.getD 3072 dflt)) = true := by
  decide +kernel

theorem props13_3073 : (graphEndpointDecision (level13.getD 3073 dflt) && connCheck (level13.getD 3073 dflt) &&
    !graphPlanarDecision (level13.getD 3073 dflt)) = true := by
  decide +kernel

theorem props13_3074 : (graphEndpointDecision (level13.getD 3074 dflt) && connCheck (level13.getD 3074 dflt) &&
    !graphPlanarDecision (level13.getD 3074 dflt)) = true := by
  decide +kernel

theorem props13_3075 : (graphEndpointDecision (level13.getD 3075 dflt) && connCheck (level13.getD 3075 dflt) &&
    !graphPlanarDecision (level13.getD 3075 dflt)) = true := by
  decide +kernel

theorem props13_3076 : (graphEndpointDecision (level13.getD 3076 dflt) && connCheck (level13.getD 3076 dflt) &&
    !graphPlanarDecision (level13.getD 3076 dflt)) = true := by
  decide +kernel

theorem props13_3077 : (graphEndpointDecision (level13.getD 3077 dflt) && connCheck (level13.getD 3077 dflt) &&
    !graphPlanarDecision (level13.getD 3077 dflt)) = true := by
  decide +kernel

theorem props13_3078 : (graphEndpointDecision (level13.getD 3078 dflt) && connCheck (level13.getD 3078 dflt) &&
    !graphPlanarDecision (level13.getD 3078 dflt)) = true := by
  decide +kernel

theorem props13_3079 : (graphEndpointDecision (level13.getD 3079 dflt) && connCheck (level13.getD 3079 dflt) &&
    !graphPlanarDecision (level13.getD 3079 dflt)) = true := by
  decide +kernel

theorem props13_chunk307 : ∀ i ∈ List.range' 3070 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3070 ∨ i = 3071 ∨ i = 3072 ∨ i = 3073 ∨ i = 3074 ∨ i = 3075 ∨ i = 3076 ∨ i = 3077 ∨ i = 3078 ∨ i = 3079 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3070, props13_3071, props13_3072, props13_3073, props13_3074, props13_3075, props13_3076, props13_3077, props13_3078, props13_3079]

end SymPlGH.Paper.Census
