module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_4320 : (graphEndpointDecision (level13.getD 4320 dflt) && connCheck (level13.getD 4320 dflt) &&
    !graphPlanarDecision (level13.getD 4320 dflt)) = true := by
  decide +kernel

theorem props13_4321 : (graphEndpointDecision (level13.getD 4321 dflt) && connCheck (level13.getD 4321 dflt) &&
    !graphPlanarDecision (level13.getD 4321 dflt)) = true := by
  decide +kernel

theorem props13_4322 : (graphEndpointDecision (level13.getD 4322 dflt) && connCheck (level13.getD 4322 dflt) &&
    !graphPlanarDecision (level13.getD 4322 dflt)) = true := by
  decide +kernel

theorem props13_4323 : (graphEndpointDecision (level13.getD 4323 dflt) && connCheck (level13.getD 4323 dflt) &&
    !graphPlanarDecision (level13.getD 4323 dflt)) = true := by
  decide +kernel

theorem props13_4324 : (graphEndpointDecision (level13.getD 4324 dflt) && connCheck (level13.getD 4324 dflt) &&
    !graphPlanarDecision (level13.getD 4324 dflt)) = true := by
  decide +kernel

theorem props13_chunk432 : ∀ i ∈ List.range' 4320 5, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4320 ∨ i = 4321 ∨ i = 4322 ∨ i = 4323 ∨ i = 4324 by omega) with rfl | rfl | rfl | rfl | rfl
  exacts [props13_4320, props13_4321, props13_4322, props13_4323, props13_4324]

end SymPlGH.Paper.Census
