module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_70 : (graphEndpointDecision (level12.getD 70 dflt) && connCheck (level12.getD 70 dflt) &&
    !graphPlanarDecision (level12.getD 70 dflt)) = true := by
  decide +kernel

theorem props12_71 : (graphEndpointDecision (level12.getD 71 dflt) && connCheck (level12.getD 71 dflt) &&
    !graphPlanarDecision (level12.getD 71 dflt)) = true := by
  decide +kernel

theorem props12_72 : (graphEndpointDecision (level12.getD 72 dflt) && connCheck (level12.getD 72 dflt) &&
    !graphPlanarDecision (level12.getD 72 dflt)) = true := by
  decide +kernel

theorem props12_73 : (graphEndpointDecision (level12.getD 73 dflt) && connCheck (level12.getD 73 dflt) &&
    !graphPlanarDecision (level12.getD 73 dflt)) = true := by
  decide +kernel

theorem props12_74 : (graphEndpointDecision (level12.getD 74 dflt) && connCheck (level12.getD 74 dflt) &&
    !graphPlanarDecision (level12.getD 74 dflt)) = true := by
  decide +kernel

theorem props12_75 : (graphEndpointDecision (level12.getD 75 dflt) && connCheck (level12.getD 75 dflt) &&
    !graphPlanarDecision (level12.getD 75 dflt)) = true := by
  decide +kernel

theorem props12_76 : (graphEndpointDecision (level12.getD 76 dflt) && connCheck (level12.getD 76 dflt) &&
    !graphPlanarDecision (level12.getD 76 dflt)) = true := by
  decide +kernel

theorem props12_77 : (graphEndpointDecision (level12.getD 77 dflt) && connCheck (level12.getD 77 dflt) &&
    !graphPlanarDecision (level12.getD 77 dflt)) = true := by
  decide +kernel

theorem props12_78 : (graphEndpointDecision (level12.getD 78 dflt) && connCheck (level12.getD 78 dflt) &&
    !graphPlanarDecision (level12.getD 78 dflt)) = true := by
  decide +kernel

theorem props12_79 : (graphEndpointDecision (level12.getD 79 dflt) && connCheck (level12.getD 79 dflt) &&
    !graphPlanarDecision (level12.getD 79 dflt)) = true := by
  decide +kernel

theorem props12_chunk7 : ∀ i ∈ List.range' 70 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_70, props12_71, props12_72, props12_73, props12_74, props12_75, props12_76, props12_77, props12_78, props12_79]

end SymPlGH.Paper.Census
