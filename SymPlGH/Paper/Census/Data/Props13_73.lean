module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_730 : (graphEndpointDecision (level13.getD 730 dflt) && connCheck (level13.getD 730 dflt) &&
    !graphPlanarDecision (level13.getD 730 dflt)) = true := by
  decide +kernel

theorem props13_731 : (graphEndpointDecision (level13.getD 731 dflt) && connCheck (level13.getD 731 dflt) &&
    !graphPlanarDecision (level13.getD 731 dflt)) = true := by
  decide +kernel

theorem props13_732 : (graphEndpointDecision (level13.getD 732 dflt) && connCheck (level13.getD 732 dflt) &&
    !graphPlanarDecision (level13.getD 732 dflt)) = true := by
  decide +kernel

theorem props13_733 : (graphEndpointDecision (level13.getD 733 dflt) && connCheck (level13.getD 733 dflt) &&
    !graphPlanarDecision (level13.getD 733 dflt)) = true := by
  decide +kernel

theorem props13_734 : (graphEndpointDecision (level13.getD 734 dflt) && connCheck (level13.getD 734 dflt) &&
    !graphPlanarDecision (level13.getD 734 dflt)) = true := by
  decide +kernel

theorem props13_735 : (graphEndpointDecision (level13.getD 735 dflt) && connCheck (level13.getD 735 dflt) &&
    !graphPlanarDecision (level13.getD 735 dflt)) = true := by
  decide +kernel

theorem props13_736 : (graphEndpointDecision (level13.getD 736 dflt) && connCheck (level13.getD 736 dflt) &&
    !graphPlanarDecision (level13.getD 736 dflt)) = true := by
  decide +kernel

theorem props13_737 : (graphEndpointDecision (level13.getD 737 dflt) && connCheck (level13.getD 737 dflt) &&
    !graphPlanarDecision (level13.getD 737 dflt)) = true := by
  decide +kernel

theorem props13_738 : (graphEndpointDecision (level13.getD 738 dflt) && connCheck (level13.getD 738 dflt) &&
    !graphPlanarDecision (level13.getD 738 dflt)) = true := by
  decide +kernel

theorem props13_739 : (graphEndpointDecision (level13.getD 739 dflt) && connCheck (level13.getD 739 dflt) &&
    !graphPlanarDecision (level13.getD 739 dflt)) = true := by
  decide +kernel

theorem props13_chunk73 : ∀ i ∈ List.range' 730 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 730 ∨ i = 731 ∨ i = 732 ∨ i = 733 ∨ i = 734 ∨ i = 735 ∨ i = 736 ∨ i = 737 ∨ i = 738 ∨ i = 739 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_730, props13_731, props13_732, props13_733, props13_734, props13_735, props13_736, props13_737, props13_738, props13_739]

end SymPlGH.Paper.Census
