module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_750 : (graphEndpointDecision (level13.getD 750 dflt) && connCheck (level13.getD 750 dflt) &&
    !graphPlanarDecision (level13.getD 750 dflt)) = true := by
  decide +kernel

theorem props13_751 : (graphEndpointDecision (level13.getD 751 dflt) && connCheck (level13.getD 751 dflt) &&
    !graphPlanarDecision (level13.getD 751 dflt)) = true := by
  decide +kernel

theorem props13_752 : (graphEndpointDecision (level13.getD 752 dflt) && connCheck (level13.getD 752 dflt) &&
    !graphPlanarDecision (level13.getD 752 dflt)) = true := by
  decide +kernel

theorem props13_753 : (graphEndpointDecision (level13.getD 753 dflt) && connCheck (level13.getD 753 dflt) &&
    !graphPlanarDecision (level13.getD 753 dflt)) = true := by
  decide +kernel

theorem props13_754 : (graphEndpointDecision (level13.getD 754 dflt) && connCheck (level13.getD 754 dflt) &&
    !graphPlanarDecision (level13.getD 754 dflt)) = true := by
  decide +kernel

theorem props13_755 : (graphEndpointDecision (level13.getD 755 dflt) && connCheck (level13.getD 755 dflt) &&
    !graphPlanarDecision (level13.getD 755 dflt)) = true := by
  decide +kernel

theorem props13_756 : (graphEndpointDecision (level13.getD 756 dflt) && connCheck (level13.getD 756 dflt) &&
    !graphPlanarDecision (level13.getD 756 dflt)) = true := by
  decide +kernel

theorem props13_757 : (graphEndpointDecision (level13.getD 757 dflt) && connCheck (level13.getD 757 dflt) &&
    !graphPlanarDecision (level13.getD 757 dflt)) = true := by
  decide +kernel

theorem props13_758 : (graphEndpointDecision (level13.getD 758 dflt) && connCheck (level13.getD 758 dflt) &&
    !graphPlanarDecision (level13.getD 758 dflt)) = true := by
  decide +kernel

theorem props13_759 : (graphEndpointDecision (level13.getD 759 dflt) && connCheck (level13.getD 759 dflt) &&
    !graphPlanarDecision (level13.getD 759 dflt)) = true := by
  decide +kernel

theorem props13_chunk75 : ∀ i ∈ List.range' 750 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 750 ∨ i = 751 ∨ i = 752 ∨ i = 753 ∨ i = 754 ∨ i = 755 ∨ i = 756 ∨ i = 757 ∨ i = 758 ∨ i = 759 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_750, props13_751, props13_752, props13_753, props13_754, props13_755, props13_756, props13_757, props13_758, props13_759]

end SymPlGH.Paper.Census
