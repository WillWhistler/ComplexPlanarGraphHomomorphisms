module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4130 : (graphEndpointDecision (level13.getD 4130 dflt) && connCheck (level13.getD 4130 dflt) &&
    !graphPlanarDecision (level13.getD 4130 dflt)) = true := by
  decide +kernel

theorem props13_4131 : (graphEndpointDecision (level13.getD 4131 dflt) && connCheck (level13.getD 4131 dflt) &&
    !graphPlanarDecision (level13.getD 4131 dflt)) = true := by
  decide +kernel

theorem props13_4132 : (graphEndpointDecision (level13.getD 4132 dflt) && connCheck (level13.getD 4132 dflt) &&
    !graphPlanarDecision (level13.getD 4132 dflt)) = true := by
  decide +kernel

theorem props13_4133 : (graphEndpointDecision (level13.getD 4133 dflt) && connCheck (level13.getD 4133 dflt) &&
    !graphPlanarDecision (level13.getD 4133 dflt)) = true := by
  decide +kernel

theorem props13_4134 : (graphEndpointDecision (level13.getD 4134 dflt) && connCheck (level13.getD 4134 dflt) &&
    !graphPlanarDecision (level13.getD 4134 dflt)) = true := by
  decide +kernel

theorem props13_4135 : (graphEndpointDecision (level13.getD 4135 dflt) && connCheck (level13.getD 4135 dflt) &&
    !graphPlanarDecision (level13.getD 4135 dflt)) = true := by
  decide +kernel

theorem props13_4136 : (graphEndpointDecision (level13.getD 4136 dflt) && connCheck (level13.getD 4136 dflt) &&
    !graphPlanarDecision (level13.getD 4136 dflt)) = true := by
  decide +kernel

theorem props13_4137 : (graphEndpointDecision (level13.getD 4137 dflt) && connCheck (level13.getD 4137 dflt) &&
    !graphPlanarDecision (level13.getD 4137 dflt)) = true := by
  decide +kernel

theorem props13_4138 : (graphEndpointDecision (level13.getD 4138 dflt) && connCheck (level13.getD 4138 dflt) &&
    !graphPlanarDecision (level13.getD 4138 dflt)) = true := by
  decide +kernel

theorem props13_4139 : (graphEndpointDecision (level13.getD 4139 dflt) && connCheck (level13.getD 4139 dflt) &&
    !graphPlanarDecision (level13.getD 4139 dflt)) = true := by
  decide +kernel

theorem props13_chunk413 : ∀ i ∈ List.range' 4130 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4130 ∨ i = 4131 ∨ i = 4132 ∨ i = 4133 ∨ i = 4134 ∨ i = 4135 ∨ i = 4136 ∨ i = 4137 ∨ i = 4138 ∨ i = 4139 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_4130, props13_4131, props13_4132, props13_4133, props13_4134, props13_4135, props13_4136, props13_4137, props13_4138, props13_4139]

end SymPlGH.Paper.Census
