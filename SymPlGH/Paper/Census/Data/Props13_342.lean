module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_3420 : (graphEndpointDecision (level13.getD 3420 dflt) && connCheck (level13.getD 3420 dflt) &&
    !graphPlanarDecision (level13.getD 3420 dflt)) = true := by
  decide +kernel

theorem props13_3421 : (graphEndpointDecision (level13.getD 3421 dflt) && connCheck (level13.getD 3421 dflt) &&
    !graphPlanarDecision (level13.getD 3421 dflt)) = true := by
  decide +kernel

theorem props13_3422 : (graphEndpointDecision (level13.getD 3422 dflt) && connCheck (level13.getD 3422 dflt) &&
    !graphPlanarDecision (level13.getD 3422 dflt)) = true := by
  decide +kernel

theorem props13_3423 : (graphEndpointDecision (level13.getD 3423 dflt) && connCheck (level13.getD 3423 dflt) &&
    !graphPlanarDecision (level13.getD 3423 dflt)) = true := by
  decide +kernel

theorem props13_3424 : (graphEndpointDecision (level13.getD 3424 dflt) && connCheck (level13.getD 3424 dflt) &&
    !graphPlanarDecision (level13.getD 3424 dflt)) = true := by
  decide +kernel

theorem props13_3425 : (graphEndpointDecision (level13.getD 3425 dflt) && connCheck (level13.getD 3425 dflt) &&
    !graphPlanarDecision (level13.getD 3425 dflt)) = true := by
  decide +kernel

theorem props13_3426 : (graphEndpointDecision (level13.getD 3426 dflt) && connCheck (level13.getD 3426 dflt) &&
    !graphPlanarDecision (level13.getD 3426 dflt)) = true := by
  decide +kernel

theorem props13_3427 : (graphEndpointDecision (level13.getD 3427 dflt) && connCheck (level13.getD 3427 dflt) &&
    !graphPlanarDecision (level13.getD 3427 dflt)) = true := by
  decide +kernel

theorem props13_3428 : (graphEndpointDecision (level13.getD 3428 dflt) && connCheck (level13.getD 3428 dflt) &&
    !graphPlanarDecision (level13.getD 3428 dflt)) = true := by
  decide +kernel

theorem props13_3429 : (graphEndpointDecision (level13.getD 3429 dflt) && connCheck (level13.getD 3429 dflt) &&
    !graphPlanarDecision (level13.getD 3429 dflt)) = true := by
  decide +kernel

theorem props13_chunk342 : ∀ i ∈ List.range' 3420 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3420 ∨ i = 3421 ∨ i = 3422 ∨ i = 3423 ∨ i = 3424 ∨ i = 3425 ∨ i = 3426 ∨ i = 3427 ∨ i = 3428 ∨ i = 3429 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_3420, props13_3421, props13_3422, props13_3423, props13_3424, props13_3425, props13_3426, props13_3427, props13_3428, props13_3429]

end SymPlGH.Paper.Census
