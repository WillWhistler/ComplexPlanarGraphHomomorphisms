module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_300 : (graphEndpointDecision (level12.getD 300 dflt) && connCheck (level12.getD 300 dflt) &&
    !graphPlanarDecision (level12.getD 300 dflt)) = true := by
  decide +kernel

theorem props12_301 : (graphEndpointDecision (level12.getD 301 dflt) && connCheck (level12.getD 301 dflt) &&
    !graphPlanarDecision (level12.getD 301 dflt)) = true := by
  decide +kernel

theorem props12_302 : (graphEndpointDecision (level12.getD 302 dflt) && connCheck (level12.getD 302 dflt) &&
    !graphPlanarDecision (level12.getD 302 dflt)) = true := by
  decide +kernel

theorem props12_303 : (graphEndpointDecision (level12.getD 303 dflt) && connCheck (level12.getD 303 dflt) &&
    !graphPlanarDecision (level12.getD 303 dflt)) = true := by
  decide +kernel

theorem props12_304 : (graphEndpointDecision (level12.getD 304 dflt) && connCheck (level12.getD 304 dflt) &&
    !graphPlanarDecision (level12.getD 304 dflt)) = true := by
  decide +kernel

theorem props12_305 : (graphEndpointDecision (level12.getD 305 dflt) && connCheck (level12.getD 305 dflt) &&
    !graphPlanarDecision (level12.getD 305 dflt)) = true := by
  decide +kernel

theorem props12_306 : (graphEndpointDecision (level12.getD 306 dflt) && connCheck (level12.getD 306 dflt) &&
    !graphPlanarDecision (level12.getD 306 dflt)) = true := by
  decide +kernel

theorem props12_307 : (graphEndpointDecision (level12.getD 307 dflt) && connCheck (level12.getD 307 dflt) &&
    !graphPlanarDecision (level12.getD 307 dflt)) = true := by
  decide +kernel

theorem props12_308 : (graphEndpointDecision (level12.getD 308 dflt) && connCheck (level12.getD 308 dflt) &&
    !graphPlanarDecision (level12.getD 308 dflt)) = true := by
  decide +kernel

theorem props12_309 : (graphEndpointDecision (level12.getD 309 dflt) && connCheck (level12.getD 309 dflt) &&
    !graphPlanarDecision (level12.getD 309 dflt)) = true := by
  decide +kernel

theorem props12_chunk30 : ∀ i ∈ List.range' 300 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_300, props12_301, props12_302, props12_303, props12_304, props12_305, props12_306, props12_307, props12_308, props12_309]

end SymPlGH.Paper.Census
