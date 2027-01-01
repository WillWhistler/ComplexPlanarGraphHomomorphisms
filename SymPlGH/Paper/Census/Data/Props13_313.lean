module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3130 : (graphEndpointDecision (level13.getD 3130 dflt) && connCheck (level13.getD 3130 dflt) &&
    !graphPlanarDecision (level13.getD 3130 dflt)) = true := by
  decide +kernel

theorem props13_3131 : (graphEndpointDecision (level13.getD 3131 dflt) && connCheck (level13.getD 3131 dflt) &&
    !graphPlanarDecision (level13.getD 3131 dflt)) = true := by
  decide +kernel

theorem props13_3132 : (graphEndpointDecision (level13.getD 3132 dflt) && connCheck (level13.getD 3132 dflt) &&
    !graphPlanarDecision (level13.getD 3132 dflt)) = true := by
  decide +kernel

theorem props13_3133 : (graphEndpointDecision (level13.getD 3133 dflt) && connCheck (level13.getD 3133 dflt) &&
    !graphPlanarDecision (level13.getD 3133 dflt)) = true := by
  decide +kernel

theorem props13_3134 : (graphEndpointDecision (level13.getD 3134 dflt) && connCheck (level13.getD 3134 dflt) &&
    !graphPlanarDecision (level13.getD 3134 dflt)) = true := by
  decide +kernel

theorem props13_3135 : (graphEndpointDecision (level13.getD 3135 dflt) && connCheck (level13.getD 3135 dflt) &&
    !graphPlanarDecision (level13.getD 3135 dflt)) = true := by
  decide +kernel

theorem props13_3136 : (graphEndpointDecision (level13.getD 3136 dflt) && connCheck (level13.getD 3136 dflt) &&
    !graphPlanarDecision (level13.getD 3136 dflt)) = true := by
  decide +kernel

theorem props13_3137 : (graphEndpointDecision (level13.getD 3137 dflt) && connCheck (level13.getD 3137 dflt) &&
    !graphPlanarDecision (level13.getD 3137 dflt)) = true := by
  decide +kernel

theorem props13_3138 : (graphEndpointDecision (level13.getD 3138 dflt) && connCheck (level13.getD 3138 dflt) &&
    !graphPlanarDecision (level13.getD 3138 dflt)) = true := by
  decide +kernel

theorem props13_3139 : (graphEndpointDecision (level13.getD 3139 dflt) && connCheck (level13.getD 3139 dflt) &&
    !graphPlanarDecision (level13.getD 3139 dflt)) = true := by
  decide +kernel

theorem props13_chunk313 : ∀ i ∈ List.range' 3130 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3130 ∨ i = 3131 ∨ i = 3132 ∨ i = 3133 ∨ i = 3134 ∨ i = 3135 ∨ i = 3136 ∨ i = 3137 ∨ i = 3138 ∨ i = 3139 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3130, props13_3131, props13_3132, props13_3133, props13_3134, props13_3135, props13_3136, props13_3137, props13_3138, props13_3139]

end SymPlGH.Paper.Census
