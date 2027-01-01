module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_1250 : (graphEndpointDecision (level13.getD 1250 dflt) && connCheck (level13.getD 1250 dflt) &&
    !graphPlanarDecision (level13.getD 1250 dflt)) = true := by
  decide +kernel

theorem props13_1251 : (graphEndpointDecision (level13.getD 1251 dflt) && connCheck (level13.getD 1251 dflt) &&
    !graphPlanarDecision (level13.getD 1251 dflt)) = true := by
  decide +kernel

theorem props13_1252 : (graphEndpointDecision (level13.getD 1252 dflt) && connCheck (level13.getD 1252 dflt) &&
    !graphPlanarDecision (level13.getD 1252 dflt)) = true := by
  decide +kernel

theorem props13_1253 : (graphEndpointDecision (level13.getD 1253 dflt) && connCheck (level13.getD 1253 dflt) &&
    !graphPlanarDecision (level13.getD 1253 dflt)) = true := by
  decide +kernel

theorem props13_1254 : (graphEndpointDecision (level13.getD 1254 dflt) && connCheck (level13.getD 1254 dflt) &&
    !graphPlanarDecision (level13.getD 1254 dflt)) = true := by
  decide +kernel

theorem props13_1255 : (graphEndpointDecision (level13.getD 1255 dflt) && connCheck (level13.getD 1255 dflt) &&
    !graphPlanarDecision (level13.getD 1255 dflt)) = true := by
  decide +kernel

theorem props13_1256 : (graphEndpointDecision (level13.getD 1256 dflt) && connCheck (level13.getD 1256 dflt) &&
    !graphPlanarDecision (level13.getD 1256 dflt)) = true := by
  decide +kernel

theorem props13_1257 : (graphEndpointDecision (level13.getD 1257 dflt) && connCheck (level13.getD 1257 dflt) &&
    !graphPlanarDecision (level13.getD 1257 dflt)) = true := by
  decide +kernel

theorem props13_1258 : (graphEndpointDecision (level13.getD 1258 dflt) && connCheck (level13.getD 1258 dflt) &&
    !graphPlanarDecision (level13.getD 1258 dflt)) = true := by
  decide +kernel

theorem props13_1259 : (graphEndpointDecision (level13.getD 1259 dflt) && connCheck (level13.getD 1259 dflt) &&
    !graphPlanarDecision (level13.getD 1259 dflt)) = true := by
  decide +kernel

theorem props13_chunk125 : ∀ i ∈ List.range' 1250 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1250 ∨ i = 1251 ∨ i = 1252 ∨ i = 1253 ∨ i = 1254 ∨ i = 1255 ∨ i = 1256 ∨ i = 1257 ∨ i = 1258 ∨ i = 1259 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_1250, props13_1251, props13_1252, props13_1253, props13_1254, props13_1255, props13_1256, props13_1257, props13_1258, props13_1259]

end SymPlGH.Paper.Census
