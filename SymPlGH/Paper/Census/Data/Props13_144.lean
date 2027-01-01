module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1440 : (graphEndpointDecision (level13.getD 1440 dflt) && connCheck (level13.getD 1440 dflt) &&
    !graphPlanarDecision (level13.getD 1440 dflt)) = true := by
  decide +kernel

theorem props13_1441 : (graphEndpointDecision (level13.getD 1441 dflt) && connCheck (level13.getD 1441 dflt) &&
    !graphPlanarDecision (level13.getD 1441 dflt)) = true := by
  decide +kernel

theorem props13_1442 : (graphEndpointDecision (level13.getD 1442 dflt) && connCheck (level13.getD 1442 dflt) &&
    !graphPlanarDecision (level13.getD 1442 dflt)) = true := by
  decide +kernel

theorem props13_1443 : (graphEndpointDecision (level13.getD 1443 dflt) && connCheck (level13.getD 1443 dflt) &&
    !graphPlanarDecision (level13.getD 1443 dflt)) = true := by
  decide +kernel

theorem props13_1444 : (graphEndpointDecision (level13.getD 1444 dflt) && connCheck (level13.getD 1444 dflt) &&
    !graphPlanarDecision (level13.getD 1444 dflt)) = true := by
  decide +kernel

theorem props13_1445 : (graphEndpointDecision (level13.getD 1445 dflt) && connCheck (level13.getD 1445 dflt) &&
    !graphPlanarDecision (level13.getD 1445 dflt)) = true := by
  decide +kernel

theorem props13_1446 : (graphEndpointDecision (level13.getD 1446 dflt) && connCheck (level13.getD 1446 dflt) &&
    !graphPlanarDecision (level13.getD 1446 dflt)) = true := by
  decide +kernel

theorem props13_1447 : (graphEndpointDecision (level13.getD 1447 dflt) && connCheck (level13.getD 1447 dflt) &&
    !graphPlanarDecision (level13.getD 1447 dflt)) = true := by
  decide +kernel

theorem props13_1448 : (graphEndpointDecision (level13.getD 1448 dflt) && connCheck (level13.getD 1448 dflt) &&
    !graphPlanarDecision (level13.getD 1448 dflt)) = true := by
  decide +kernel

theorem props13_1449 : (graphEndpointDecision (level13.getD 1449 dflt) && connCheck (level13.getD 1449 dflt) &&
    !graphPlanarDecision (level13.getD 1449 dflt)) = true := by
  decide +kernel

theorem props13_chunk144 : ∀ i ∈ List.range' 1440 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1440 ∨ i = 1441 ∨ i = 1442 ∨ i = 1443 ∨ i = 1444 ∨ i = 1445 ∨ i = 1446 ∨ i = 1447 ∨ i = 1448 ∨ i = 1449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1440, props13_1441, props13_1442, props13_1443, props13_1444, props13_1445, props13_1446, props13_1447, props13_1448, props13_1449]

end SymPlGH.Paper.Census
