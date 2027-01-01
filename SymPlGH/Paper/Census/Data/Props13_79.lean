module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_790 : (graphEndpointDecision (level13.getD 790 dflt) && connCheck (level13.getD 790 dflt) &&
    !graphPlanarDecision (level13.getD 790 dflt)) = true := by
  decide +kernel

theorem props13_791 : (graphEndpointDecision (level13.getD 791 dflt) && connCheck (level13.getD 791 dflt) &&
    !graphPlanarDecision (level13.getD 791 dflt)) = true := by
  decide +kernel

theorem props13_792 : (graphEndpointDecision (level13.getD 792 dflt) && connCheck (level13.getD 792 dflt) &&
    !graphPlanarDecision (level13.getD 792 dflt)) = true := by
  decide +kernel

theorem props13_793 : (graphEndpointDecision (level13.getD 793 dflt) && connCheck (level13.getD 793 dflt) &&
    !graphPlanarDecision (level13.getD 793 dflt)) = true := by
  decide +kernel

theorem props13_794 : (graphEndpointDecision (level13.getD 794 dflt) && connCheck (level13.getD 794 dflt) &&
    !graphPlanarDecision (level13.getD 794 dflt)) = true := by
  decide +kernel

theorem props13_795 : (graphEndpointDecision (level13.getD 795 dflt) && connCheck (level13.getD 795 dflt) &&
    !graphPlanarDecision (level13.getD 795 dflt)) = true := by
  decide +kernel

theorem props13_796 : (graphEndpointDecision (level13.getD 796 dflt) && connCheck (level13.getD 796 dflt) &&
    !graphPlanarDecision (level13.getD 796 dflt)) = true := by
  decide +kernel

theorem props13_797 : (graphEndpointDecision (level13.getD 797 dflt) && connCheck (level13.getD 797 dflt) &&
    !graphPlanarDecision (level13.getD 797 dflt)) = true := by
  decide +kernel

theorem props13_798 : (graphEndpointDecision (level13.getD 798 dflt) && connCheck (level13.getD 798 dflt) &&
    !graphPlanarDecision (level13.getD 798 dflt)) = true := by
  decide +kernel

theorem props13_799 : (graphEndpointDecision (level13.getD 799 dflt) && connCheck (level13.getD 799 dflt) &&
    !graphPlanarDecision (level13.getD 799 dflt)) = true := by
  decide +kernel

theorem props13_chunk79 : ∀ i ∈ List.range' 790 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 790 ∨ i = 791 ∨ i = 792 ∨ i = 793 ∨ i = 794 ∨ i = 795 ∨ i = 796 ∨ i = 797 ∨ i = 798 ∨ i = 799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_790, props13_791, props13_792, props13_793, props13_794, props13_795, props13_796, props13_797, props13_798, props13_799]

end SymPlGH.Paper.Census
