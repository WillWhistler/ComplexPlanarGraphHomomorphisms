module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3730 : (graphEndpointDecision (level13.getD 3730 dflt) && connCheck (level13.getD 3730 dflt) &&
    !graphPlanarDecision (level13.getD 3730 dflt)) = true := by
  decide +kernel

theorem props13_3731 : (graphEndpointDecision (level13.getD 3731 dflt) && connCheck (level13.getD 3731 dflt) &&
    !graphPlanarDecision (level13.getD 3731 dflt)) = true := by
  decide +kernel

theorem props13_3732 : (graphEndpointDecision (level13.getD 3732 dflt) && connCheck (level13.getD 3732 dflt) &&
    !graphPlanarDecision (level13.getD 3732 dflt)) = true := by
  decide +kernel

theorem props13_3733 : (graphEndpointDecision (level13.getD 3733 dflt) && connCheck (level13.getD 3733 dflt) &&
    !graphPlanarDecision (level13.getD 3733 dflt)) = true := by
  decide +kernel

theorem props13_3734 : (graphEndpointDecision (level13.getD 3734 dflt) && connCheck (level13.getD 3734 dflt) &&
    !graphPlanarDecision (level13.getD 3734 dflt)) = true := by
  decide +kernel

theorem props13_3735 : (graphEndpointDecision (level13.getD 3735 dflt) && connCheck (level13.getD 3735 dflt) &&
    !graphPlanarDecision (level13.getD 3735 dflt)) = true := by
  decide +kernel

theorem props13_3736 : (graphEndpointDecision (level13.getD 3736 dflt) && connCheck (level13.getD 3736 dflt) &&
    !graphPlanarDecision (level13.getD 3736 dflt)) = true := by
  decide +kernel

theorem props13_3737 : (graphEndpointDecision (level13.getD 3737 dflt) && connCheck (level13.getD 3737 dflt) &&
    !graphPlanarDecision (level13.getD 3737 dflt)) = true := by
  decide +kernel

theorem props13_3738 : (graphEndpointDecision (level13.getD 3738 dflt) && connCheck (level13.getD 3738 dflt) &&
    !graphPlanarDecision (level13.getD 3738 dflt)) = true := by
  decide +kernel

theorem props13_3739 : (graphEndpointDecision (level13.getD 3739 dflt) && connCheck (level13.getD 3739 dflt) &&
    !graphPlanarDecision (level13.getD 3739 dflt)) = true := by
  decide +kernel

theorem props13_chunk373 : ∀ i ∈ List.range' 3730 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3730 ∨ i = 3731 ∨ i = 3732 ∨ i = 3733 ∨ i = 3734 ∨ i = 3735 ∨ i = 3736 ∨ i = 3737 ∨ i = 3738 ∨ i = 3739 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3730, props13_3731, props13_3732, props13_3733, props13_3734, props13_3735, props13_3736, props13_3737, props13_3738, props13_3739]

end SymPlGH.Paper.Census
