module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_610 : (graphEndpointDecision (level13.getD 610 dflt) && connCheck (level13.getD 610 dflt) &&
    !graphPlanarDecision (level13.getD 610 dflt)) = true := by
  decide +kernel

theorem props13_611 : (graphEndpointDecision (level13.getD 611 dflt) && connCheck (level13.getD 611 dflt) &&
    !graphPlanarDecision (level13.getD 611 dflt)) = true := by
  decide +kernel

theorem props13_612 : (graphEndpointDecision (level13.getD 612 dflt) && connCheck (level13.getD 612 dflt) &&
    !graphPlanarDecision (level13.getD 612 dflt)) = true := by
  decide +kernel

theorem props13_613 : (graphEndpointDecision (level13.getD 613 dflt) && connCheck (level13.getD 613 dflt) &&
    !graphPlanarDecision (level13.getD 613 dflt)) = true := by
  decide +kernel

theorem props13_614 : (graphEndpointDecision (level13.getD 614 dflt) && connCheck (level13.getD 614 dflt) &&
    !graphPlanarDecision (level13.getD 614 dflt)) = true := by
  decide +kernel

theorem props13_615 : (graphEndpointDecision (level13.getD 615 dflt) && connCheck (level13.getD 615 dflt) &&
    !graphPlanarDecision (level13.getD 615 dflt)) = true := by
  decide +kernel

theorem props13_616 : (graphEndpointDecision (level13.getD 616 dflt) && connCheck (level13.getD 616 dflt) &&
    !graphPlanarDecision (level13.getD 616 dflt)) = true := by
  decide +kernel

theorem props13_617 : (graphEndpointDecision (level13.getD 617 dflt) && connCheck (level13.getD 617 dflt) &&
    !graphPlanarDecision (level13.getD 617 dflt)) = true := by
  decide +kernel

theorem props13_618 : (graphEndpointDecision (level13.getD 618 dflt) && connCheck (level13.getD 618 dflt) &&
    !graphPlanarDecision (level13.getD 618 dflt)) = true := by
  decide +kernel

theorem props13_619 : (graphEndpointDecision (level13.getD 619 dflt) && connCheck (level13.getD 619 dflt) &&
    !graphPlanarDecision (level13.getD 619 dflt)) = true := by
  decide +kernel

theorem props13_chunk61 : ∀ i ∈ List.range' 610 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 610 ∨ i = 611 ∨ i = 612 ∨ i = 613 ∨ i = 614 ∨ i = 615 ∨ i = 616 ∨ i = 617 ∨ i = 618 ∨ i = 619 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_610, props13_611, props13_612, props13_613, props13_614, props13_615, props13_616, props13_617, props13_618, props13_619]

end SymPlGH.Paper.Census
