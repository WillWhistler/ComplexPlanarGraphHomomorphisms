module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_620 : (graphEndpointDecision (level13.getD 620 dflt) && connCheck (level13.getD 620 dflt) &&
    !graphPlanarDecision (level13.getD 620 dflt)) = true := by
  decide +kernel

theorem props13_621 : (graphEndpointDecision (level13.getD 621 dflt) && connCheck (level13.getD 621 dflt) &&
    !graphPlanarDecision (level13.getD 621 dflt)) = true := by
  decide +kernel

theorem props13_622 : (graphEndpointDecision (level13.getD 622 dflt) && connCheck (level13.getD 622 dflt) &&
    !graphPlanarDecision (level13.getD 622 dflt)) = true := by
  decide +kernel

theorem props13_623 : (graphEndpointDecision (level13.getD 623 dflt) && connCheck (level13.getD 623 dflt) &&
    !graphPlanarDecision (level13.getD 623 dflt)) = true := by
  decide +kernel

theorem props13_624 : (graphEndpointDecision (level13.getD 624 dflt) && connCheck (level13.getD 624 dflt) &&
    !graphPlanarDecision (level13.getD 624 dflt)) = true := by
  decide +kernel

theorem props13_625 : (graphEndpointDecision (level13.getD 625 dflt) && connCheck (level13.getD 625 dflt) &&
    !graphPlanarDecision (level13.getD 625 dflt)) = true := by
  decide +kernel

theorem props13_626 : (graphEndpointDecision (level13.getD 626 dflt) && connCheck (level13.getD 626 dflt) &&
    !graphPlanarDecision (level13.getD 626 dflt)) = true := by
  decide +kernel

theorem props13_627 : (graphEndpointDecision (level13.getD 627 dflt) && connCheck (level13.getD 627 dflt) &&
    !graphPlanarDecision (level13.getD 627 dflt)) = true := by
  decide +kernel

theorem props13_628 : (graphEndpointDecision (level13.getD 628 dflt) && connCheck (level13.getD 628 dflt) &&
    !graphPlanarDecision (level13.getD 628 dflt)) = true := by
  decide +kernel

theorem props13_629 : (graphEndpointDecision (level13.getD 629 dflt) && connCheck (level13.getD 629 dflt) &&
    !graphPlanarDecision (level13.getD 629 dflt)) = true := by
  decide +kernel

theorem props13_chunk62 : ∀ i ∈ List.range' 620 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 620 ∨ i = 621 ∨ i = 622 ∨ i = 623 ∨ i = 624 ∨ i = 625 ∨ i = 626 ∨ i = 627 ∨ i = 628 ∨ i = 629 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_620, props13_621, props13_622, props13_623, props13_624, props13_625, props13_626, props13_627, props13_628, props13_629]

end SymPlGH.Paper.Census
