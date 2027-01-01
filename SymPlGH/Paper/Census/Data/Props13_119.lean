module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1190 : (graphEndpointDecision (level13.getD 1190 dflt) && connCheck (level13.getD 1190 dflt) &&
    !graphPlanarDecision (level13.getD 1190 dflt)) = true := by
  decide +kernel

theorem props13_1191 : (graphEndpointDecision (level13.getD 1191 dflt) && connCheck (level13.getD 1191 dflt) &&
    !graphPlanarDecision (level13.getD 1191 dflt)) = true := by
  decide +kernel

theorem props13_1192 : (graphEndpointDecision (level13.getD 1192 dflt) && connCheck (level13.getD 1192 dflt) &&
    !graphPlanarDecision (level13.getD 1192 dflt)) = true := by
  decide +kernel

theorem props13_1193 : (graphEndpointDecision (level13.getD 1193 dflt) && connCheck (level13.getD 1193 dflt) &&
    !graphPlanarDecision (level13.getD 1193 dflt)) = true := by
  decide +kernel

theorem props13_1194 : (graphEndpointDecision (level13.getD 1194 dflt) && connCheck (level13.getD 1194 dflt) &&
    !graphPlanarDecision (level13.getD 1194 dflt)) = true := by
  decide +kernel

theorem props13_1195 : (graphEndpointDecision (level13.getD 1195 dflt) && connCheck (level13.getD 1195 dflt) &&
    !graphPlanarDecision (level13.getD 1195 dflt)) = true := by
  decide +kernel

theorem props13_1196 : (graphEndpointDecision (level13.getD 1196 dflt) && connCheck (level13.getD 1196 dflt) &&
    !graphPlanarDecision (level13.getD 1196 dflt)) = true := by
  decide +kernel

theorem props13_1197 : (graphEndpointDecision (level13.getD 1197 dflt) && connCheck (level13.getD 1197 dflt) &&
    !graphPlanarDecision (level13.getD 1197 dflt)) = true := by
  decide +kernel

theorem props13_1198 : (graphEndpointDecision (level13.getD 1198 dflt) && connCheck (level13.getD 1198 dflt) &&
    !graphPlanarDecision (level13.getD 1198 dflt)) = true := by
  decide +kernel

theorem props13_1199 : (graphEndpointDecision (level13.getD 1199 dflt) && connCheck (level13.getD 1199 dflt) &&
    !graphPlanarDecision (level13.getD 1199 dflt)) = true := by
  decide +kernel

theorem props13_chunk119 : ∀ i ∈ List.range' 1190 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1190 ∨ i = 1191 ∨ i = 1192 ∨ i = 1193 ∨ i = 1194 ∨ i = 1195 ∨ i = 1196 ∨ i = 1197 ∨ i = 1198 ∨ i = 1199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1190, props13_1191, props13_1192, props13_1193, props13_1194, props13_1195, props13_1196, props13_1197, props13_1198, props13_1199]

end SymPlGH.Paper.Census
