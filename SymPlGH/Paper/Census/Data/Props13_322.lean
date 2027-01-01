module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3220 : (graphEndpointDecision (level13.getD 3220 dflt) && connCheck (level13.getD 3220 dflt) &&
    !graphPlanarDecision (level13.getD 3220 dflt)) = true := by
  decide +kernel

theorem props13_3221 : (graphEndpointDecision (level13.getD 3221 dflt) && connCheck (level13.getD 3221 dflt) &&
    !graphPlanarDecision (level13.getD 3221 dflt)) = true := by
  decide +kernel

theorem props13_3222 : (graphEndpointDecision (level13.getD 3222 dflt) && connCheck (level13.getD 3222 dflt) &&
    !graphPlanarDecision (level13.getD 3222 dflt)) = true := by
  decide +kernel

theorem props13_3223 : (graphEndpointDecision (level13.getD 3223 dflt) && connCheck (level13.getD 3223 dflt) &&
    !graphPlanarDecision (level13.getD 3223 dflt)) = true := by
  decide +kernel

theorem props13_3224 : (graphEndpointDecision (level13.getD 3224 dflt) && connCheck (level13.getD 3224 dflt) &&
    !graphPlanarDecision (level13.getD 3224 dflt)) = true := by
  decide +kernel

theorem props13_3225 : (graphEndpointDecision (level13.getD 3225 dflt) && connCheck (level13.getD 3225 dflt) &&
    !graphPlanarDecision (level13.getD 3225 dflt)) = true := by
  decide +kernel

theorem props13_3226 : (graphEndpointDecision (level13.getD 3226 dflt) && connCheck (level13.getD 3226 dflt) &&
    !graphPlanarDecision (level13.getD 3226 dflt)) = true := by
  decide +kernel

theorem props13_3227 : (graphEndpointDecision (level13.getD 3227 dflt) && connCheck (level13.getD 3227 dflt) &&
    !graphPlanarDecision (level13.getD 3227 dflt)) = true := by
  decide +kernel

theorem props13_3228 : (graphEndpointDecision (level13.getD 3228 dflt) && connCheck (level13.getD 3228 dflt) &&
    !graphPlanarDecision (level13.getD 3228 dflt)) = true := by
  decide +kernel

theorem props13_3229 : (graphEndpointDecision (level13.getD 3229 dflt) && connCheck (level13.getD 3229 dflt) &&
    !graphPlanarDecision (level13.getD 3229 dflt)) = true := by
  decide +kernel

theorem props13_chunk322 : ∀ i ∈ List.range' 3220 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3220 ∨ i = 3221 ∨ i = 3222 ∨ i = 3223 ∨ i = 3224 ∨ i = 3225 ∨ i = 3226 ∨ i = 3227 ∨ i = 3228 ∨ i = 3229 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3220, props13_3221, props13_3222, props13_3223, props13_3224, props13_3225, props13_3226, props13_3227, props13_3228, props13_3229]

end SymPlGH.Paper.Census
