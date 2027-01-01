module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_2890 : (graphEndpointDecision (level13.getD 2890 dflt) && connCheck (level13.getD 2890 dflt) &&
    !graphPlanarDecision (level13.getD 2890 dflt)) = true := by
  decide +kernel

theorem props13_2891 : (graphEndpointDecision (level13.getD 2891 dflt) && connCheck (level13.getD 2891 dflt) &&
    !graphPlanarDecision (level13.getD 2891 dflt)) = true := by
  decide +kernel

theorem props13_2892 : (graphEndpointDecision (level13.getD 2892 dflt) && connCheck (level13.getD 2892 dflt) &&
    !graphPlanarDecision (level13.getD 2892 dflt)) = true := by
  decide +kernel

theorem props13_2893 : (graphEndpointDecision (level13.getD 2893 dflt) && connCheck (level13.getD 2893 dflt) &&
    !graphPlanarDecision (level13.getD 2893 dflt)) = true := by
  decide +kernel

theorem props13_2894 : (graphEndpointDecision (level13.getD 2894 dflt) && connCheck (level13.getD 2894 dflt) &&
    !graphPlanarDecision (level13.getD 2894 dflt)) = true := by
  decide +kernel

theorem props13_2895 : (graphEndpointDecision (level13.getD 2895 dflt) && connCheck (level13.getD 2895 dflt) &&
    !graphPlanarDecision (level13.getD 2895 dflt)) = true := by
  decide +kernel

theorem props13_2896 : (graphEndpointDecision (level13.getD 2896 dflt) && connCheck (level13.getD 2896 dflt) &&
    !graphPlanarDecision (level13.getD 2896 dflt)) = true := by
  decide +kernel

theorem props13_2897 : (graphEndpointDecision (level13.getD 2897 dflt) && connCheck (level13.getD 2897 dflt) &&
    !graphPlanarDecision (level13.getD 2897 dflt)) = true := by
  decide +kernel

theorem props13_2898 : (graphEndpointDecision (level13.getD 2898 dflt) && connCheck (level13.getD 2898 dflt) &&
    !graphPlanarDecision (level13.getD 2898 dflt)) = true := by
  decide +kernel

theorem props13_2899 : (graphEndpointDecision (level13.getD 2899 dflt) && connCheck (level13.getD 2899 dflt) &&
    !graphPlanarDecision (level13.getD 2899 dflt)) = true := by
  decide +kernel

theorem props13_chunk289 : ∀ i ∈ List.range' 2890 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2890 ∨ i = 2891 ∨ i = 2892 ∨ i = 2893 ∨ i = 2894 ∨ i = 2895 ∨ i = 2896 ∨ i = 2897 ∨ i = 2898 ∨ i = 2899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_2890, props13_2891, props13_2892, props13_2893, props13_2894, props13_2895, props13_2896, props13_2897, props13_2898, props13_2899]

end SymPlGH.Paper.Census
