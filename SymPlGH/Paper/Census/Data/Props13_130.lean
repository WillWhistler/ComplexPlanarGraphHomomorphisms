module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1300 : (graphEndpointDecision (level13.getD 1300 dflt) && connCheck (level13.getD 1300 dflt) &&
    !graphPlanarDecision (level13.getD 1300 dflt)) = true := by
  decide +kernel

theorem props13_1301 : (graphEndpointDecision (level13.getD 1301 dflt) && connCheck (level13.getD 1301 dflt) &&
    !graphPlanarDecision (level13.getD 1301 dflt)) = true := by
  decide +kernel

theorem props13_1302 : (graphEndpointDecision (level13.getD 1302 dflt) && connCheck (level13.getD 1302 dflt) &&
    !graphPlanarDecision (level13.getD 1302 dflt)) = true := by
  decide +kernel

theorem props13_1303 : (graphEndpointDecision (level13.getD 1303 dflt) && connCheck (level13.getD 1303 dflt) &&
    !graphPlanarDecision (level13.getD 1303 dflt)) = true := by
  decide +kernel

theorem props13_1304 : (graphEndpointDecision (level13.getD 1304 dflt) && connCheck (level13.getD 1304 dflt) &&
    !graphPlanarDecision (level13.getD 1304 dflt)) = true := by
  decide +kernel

theorem props13_1305 : (graphEndpointDecision (level13.getD 1305 dflt) && connCheck (level13.getD 1305 dflt) &&
    !graphPlanarDecision (level13.getD 1305 dflt)) = true := by
  decide +kernel

theorem props13_1306 : (graphEndpointDecision (level13.getD 1306 dflt) && connCheck (level13.getD 1306 dflt) &&
    !graphPlanarDecision (level13.getD 1306 dflt)) = true := by
  decide +kernel

theorem props13_1307 : (graphEndpointDecision (level13.getD 1307 dflt) && connCheck (level13.getD 1307 dflt) &&
    !graphPlanarDecision (level13.getD 1307 dflt)) = true := by
  decide +kernel

theorem props13_1308 : (graphEndpointDecision (level13.getD 1308 dflt) && connCheck (level13.getD 1308 dflt) &&
    !graphPlanarDecision (level13.getD 1308 dflt)) = true := by
  decide +kernel

theorem props13_1309 : (graphEndpointDecision (level13.getD 1309 dflt) && connCheck (level13.getD 1309 dflt) &&
    !graphPlanarDecision (level13.getD 1309 dflt)) = true := by
  decide +kernel

theorem props13_chunk130 : ∀ i ∈ List.range' 1300 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1300 ∨ i = 1301 ∨ i = 1302 ∨ i = 1303 ∨ i = 1304 ∨ i = 1305 ∨ i = 1306 ∨ i = 1307 ∨ i = 1308 ∨ i = 1309 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1300, props13_1301, props13_1302, props13_1303, props13_1304, props13_1305, props13_1306, props13_1307, props13_1308, props13_1309]

end SymPlGH.Paper.Census
