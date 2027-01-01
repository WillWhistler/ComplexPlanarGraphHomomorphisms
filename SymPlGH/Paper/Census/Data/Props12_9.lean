module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props12_90 : (graphEndpointDecision (level12.getD 90 dflt) && connCheck (level12.getD 90 dflt) &&
    !graphPlanarDecision (level12.getD 90 dflt)) = true := by
  decide +kernel

theorem props12_91 : (graphEndpointDecision (level12.getD 91 dflt) && connCheck (level12.getD 91 dflt) &&
    !graphPlanarDecision (level12.getD 91 dflt)) = true := by
  decide +kernel

theorem props12_92 : (graphEndpointDecision (level12.getD 92 dflt) && connCheck (level12.getD 92 dflt) &&
    !graphPlanarDecision (level12.getD 92 dflt)) = true := by
  decide +kernel

theorem props12_93 : (graphEndpointDecision (level12.getD 93 dflt) && connCheck (level12.getD 93 dflt) &&
    !graphPlanarDecision (level12.getD 93 dflt)) = true := by
  decide +kernel

theorem props12_94 : (graphEndpointDecision (level12.getD 94 dflt) && connCheck (level12.getD 94 dflt) &&
    !graphPlanarDecision (level12.getD 94 dflt)) = true := by
  decide +kernel

theorem props12_95 : (graphEndpointDecision (level12.getD 95 dflt) && connCheck (level12.getD 95 dflt) &&
    !graphPlanarDecision (level12.getD 95 dflt)) = true := by
  decide +kernel

theorem props12_96 : (graphEndpointDecision (level12.getD 96 dflt) && connCheck (level12.getD 96 dflt) &&
    !graphPlanarDecision (level12.getD 96 dflt)) = true := by
  decide +kernel

theorem props12_97 : (graphEndpointDecision (level12.getD 97 dflt) && connCheck (level12.getD 97 dflt) &&
    !graphPlanarDecision (level12.getD 97 dflt)) = true := by
  decide +kernel

theorem props12_98 : (graphEndpointDecision (level12.getD 98 dflt) && connCheck (level12.getD 98 dflt) &&
    !graphPlanarDecision (level12.getD 98 dflt)) = true := by
  decide +kernel

theorem props12_99 : (graphEndpointDecision (level12.getD 99 dflt) && connCheck (level12.getD 99 dflt) &&
    !graphPlanarDecision (level12.getD 99 dflt)) = true := by
  decide +kernel

theorem props12_chunk9 : ∀ i ∈ List.range' 90 10, (graphEndpointDecision (level12.getD i dflt) && connCheck (level12.getD i dflt) &&
    !graphPlanarDecision (level12.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props12_90, props12_91, props12_92, props12_93, props12_94, props12_95, props12_96, props12_97, props12_98, props12_99]

end SymPlGH.Paper.Census
