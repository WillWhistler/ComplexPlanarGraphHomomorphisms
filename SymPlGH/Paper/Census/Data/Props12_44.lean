module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_440 : (graphEndpointDecision (level12.getD 440 dflt) && connCheck (level12.getD 440 dflt) &&
    !graphPlanarDecision (level12.getD 440 dflt)) = true := by
  decide +kernel

theorem props12_441 : (graphEndpointDecision (level12.getD 441 dflt) && connCheck (level12.getD 441 dflt) &&
    !graphPlanarDecision (level12.getD 441 dflt)) = true := by
  decide +kernel

theorem props12_442 : (graphEndpointDecision (level12.getD 442 dflt) && connCheck (level12.getD 442 dflt) &&
    !graphPlanarDecision (level12.getD 442 dflt)) = true := by
  decide +kernel

theorem props12_443 : (graphEndpointDecision (level12.getD 443 dflt) && connCheck (level12.getD 443 dflt) &&
    !graphPlanarDecision (level12.getD 443 dflt)) = true := by
  decide +kernel

theorem props12_444 : (graphEndpointDecision (level12.getD 444 dflt) && connCheck (level12.getD 444 dflt) &&
    !graphPlanarDecision (level12.getD 444 dflt)) = true := by
  decide +kernel

theorem props12_445 : (graphEndpointDecision (level12.getD 445 dflt) && connCheck (level12.getD 445 dflt) &&
    !graphPlanarDecision (level12.getD 445 dflt)) = true := by
  decide +kernel

theorem props12_446 : (graphEndpointDecision (level12.getD 446 dflt) && connCheck (level12.getD 446 dflt) &&
    !graphPlanarDecision (level12.getD 446 dflt)) = true := by
  decide +kernel

theorem props12_447 : (graphEndpointDecision (level12.getD 447 dflt) && connCheck (level12.getD 447 dflt) &&
    !graphPlanarDecision (level12.getD 447 dflt)) = true := by
  decide +kernel

theorem props12_448 : (graphEndpointDecision (level12.getD 448 dflt) && connCheck (level12.getD 448 dflt) &&
    !graphPlanarDecision (level12.getD 448 dflt)) = true := by
  decide +kernel

theorem props12_449 : (graphEndpointDecision (level12.getD 449 dflt) && connCheck (level12.getD 449 dflt) &&
    !graphPlanarDecision (level12.getD 449 dflt)) = true := by
  decide +kernel

theorem props12_chunk44 : ∀ i ∈ List.range' 440 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 ∨ i = 448 ∨ i = 449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_440, props12_441, props12_442, props12_443, props12_444, props12_445, props12_446, props12_447, props12_448, props12_449]

end SymPlGH.Paper.Census
