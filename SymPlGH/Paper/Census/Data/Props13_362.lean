module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3620 : (graphEndpointDecision (level13.getD 3620 dflt) && connCheck (level13.getD 3620 dflt) &&
    !graphPlanarDecision (level13.getD 3620 dflt)) = true := by
  decide +kernel

theorem props13_3621 : (graphEndpointDecision (level13.getD 3621 dflt) && connCheck (level13.getD 3621 dflt) &&
    !graphPlanarDecision (level13.getD 3621 dflt)) = true := by
  decide +kernel

theorem props13_3622 : (graphEndpointDecision (level13.getD 3622 dflt) && connCheck (level13.getD 3622 dflt) &&
    !graphPlanarDecision (level13.getD 3622 dflt)) = true := by
  decide +kernel

theorem props13_3623 : (graphEndpointDecision (level13.getD 3623 dflt) && connCheck (level13.getD 3623 dflt) &&
    !graphPlanarDecision (level13.getD 3623 dflt)) = true := by
  decide +kernel

theorem props13_3624 : (graphEndpointDecision (level13.getD 3624 dflt) && connCheck (level13.getD 3624 dflt) &&
    !graphPlanarDecision (level13.getD 3624 dflt)) = true := by
  decide +kernel

theorem props13_3625 : (graphEndpointDecision (level13.getD 3625 dflt) && connCheck (level13.getD 3625 dflt) &&
    !graphPlanarDecision (level13.getD 3625 dflt)) = true := by
  decide +kernel

theorem props13_3626 : (graphEndpointDecision (level13.getD 3626 dflt) && connCheck (level13.getD 3626 dflt) &&
    !graphPlanarDecision (level13.getD 3626 dflt)) = true := by
  decide +kernel

theorem props13_3627 : (graphEndpointDecision (level13.getD 3627 dflt) && connCheck (level13.getD 3627 dflt) &&
    !graphPlanarDecision (level13.getD 3627 dflt)) = true := by
  decide +kernel

theorem props13_3628 : (graphEndpointDecision (level13.getD 3628 dflt) && connCheck (level13.getD 3628 dflt) &&
    !graphPlanarDecision (level13.getD 3628 dflt)) = true := by
  decide +kernel

theorem props13_3629 : (graphEndpointDecision (level13.getD 3629 dflt) && connCheck (level13.getD 3629 dflt) &&
    !graphPlanarDecision (level13.getD 3629 dflt)) = true := by
  decide +kernel

theorem props13_chunk362 : ∀ i ∈ List.range' 3620 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3620 ∨ i = 3621 ∨ i = 3622 ∨ i = 3623 ∨ i = 3624 ∨ i = 3625 ∨ i = 3626 ∨ i = 3627 ∨ i = 3628 ∨ i = 3629 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3620, props13_3621, props13_3622, props13_3623, props13_3624, props13_3625, props13_3626, props13_3627, props13_3628, props13_3629]

end SymPlGH.Paper.Census
