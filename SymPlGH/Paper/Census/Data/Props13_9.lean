module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_90 : (graphEndpointDecision (level13.getD 90 dflt) && connCheck (level13.getD 90 dflt) &&
    !graphPlanarDecision (level13.getD 90 dflt)) = true := by
  decide +kernel

theorem props13_91 : (graphEndpointDecision (level13.getD 91 dflt) && connCheck (level13.getD 91 dflt) &&
    !graphPlanarDecision (level13.getD 91 dflt)) = true := by
  decide +kernel

theorem props13_92 : (graphEndpointDecision (level13.getD 92 dflt) && connCheck (level13.getD 92 dflt) &&
    !graphPlanarDecision (level13.getD 92 dflt)) = true := by
  decide +kernel

theorem props13_93 : (graphEndpointDecision (level13.getD 93 dflt) && connCheck (level13.getD 93 dflt) &&
    !graphPlanarDecision (level13.getD 93 dflt)) = true := by
  decide +kernel

theorem props13_94 : (graphEndpointDecision (level13.getD 94 dflt) && connCheck (level13.getD 94 dflt) &&
    !graphPlanarDecision (level13.getD 94 dflt)) = true := by
  decide +kernel

theorem props13_95 : (graphEndpointDecision (level13.getD 95 dflt) && connCheck (level13.getD 95 dflt) &&
    !graphPlanarDecision (level13.getD 95 dflt)) = true := by
  decide +kernel

theorem props13_96 : (graphEndpointDecision (level13.getD 96 dflt) && connCheck (level13.getD 96 dflt) &&
    !graphPlanarDecision (level13.getD 96 dflt)) = true := by
  decide +kernel

theorem props13_97 : (graphEndpointDecision (level13.getD 97 dflt) && connCheck (level13.getD 97 dflt) &&
    !graphPlanarDecision (level13.getD 97 dflt)) = true := by
  decide +kernel

theorem props13_98 : (graphEndpointDecision (level13.getD 98 dflt) && connCheck (level13.getD 98 dflt) &&
    !graphPlanarDecision (level13.getD 98 dflt)) = true := by
  decide +kernel

theorem props13_99 : (graphEndpointDecision (level13.getD 99 dflt) && connCheck (level13.getD 99 dflt) &&
    !graphPlanarDecision (level13.getD 99 dflt)) = true := by
  decide +kernel

theorem props13_chunk9 : ∀ i ∈ List.range' 90 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_90, props13_91, props13_92, props13_93, props13_94, props13_95, props13_96, props13_97, props13_98, props13_99]

end SymPlGH.Paper.Census
