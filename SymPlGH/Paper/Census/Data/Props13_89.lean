module

public import SymPlGH.Paper.Census.ConnCheck
public import SymPlGH.Paper.Census.NonIso
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem props13_890 : (graphEndpointDecision (level13.getD 890 dflt) && connCheck (level13.getD 890 dflt) &&
    !graphPlanarDecision (level13.getD 890 dflt)) = true := by
  decide +kernel

theorem props13_891 : (graphEndpointDecision (level13.getD 891 dflt) && connCheck (level13.getD 891 dflt) &&
    !graphPlanarDecision (level13.getD 891 dflt)) = true := by
  decide +kernel

theorem props13_892 : (graphEndpointDecision (level13.getD 892 dflt) && connCheck (level13.getD 892 dflt) &&
    !graphPlanarDecision (level13.getD 892 dflt)) = true := by
  decide +kernel

theorem props13_893 : (graphEndpointDecision (level13.getD 893 dflt) && connCheck (level13.getD 893 dflt) &&
    !graphPlanarDecision (level13.getD 893 dflt)) = true := by
  decide +kernel

theorem props13_894 : (graphEndpointDecision (level13.getD 894 dflt) && connCheck (level13.getD 894 dflt) &&
    !graphPlanarDecision (level13.getD 894 dflt)) = true := by
  decide +kernel

theorem props13_895 : (graphEndpointDecision (level13.getD 895 dflt) && connCheck (level13.getD 895 dflt) &&
    !graphPlanarDecision (level13.getD 895 dflt)) = true := by
  decide +kernel

theorem props13_896 : (graphEndpointDecision (level13.getD 896 dflt) && connCheck (level13.getD 896 dflt) &&
    !graphPlanarDecision (level13.getD 896 dflt)) = true := by
  decide +kernel

theorem props13_897 : (graphEndpointDecision (level13.getD 897 dflt) && connCheck (level13.getD 897 dflt) &&
    !graphPlanarDecision (level13.getD 897 dflt)) = true := by
  decide +kernel

theorem props13_898 : (graphEndpointDecision (level13.getD 898 dflt) && connCheck (level13.getD 898 dflt) &&
    !graphPlanarDecision (level13.getD 898 dflt)) = true := by
  decide +kernel

theorem props13_899 : (graphEndpointDecision (level13.getD 899 dflt) && connCheck (level13.getD 899 dflt) &&
    !graphPlanarDecision (level13.getD 899 dflt)) = true := by
  decide +kernel

theorem props13_chunk89 : ∀ i ∈ List.range' 890 10, (graphEndpointDecision (level13.getD i dflt) && connCheck (level13.getD i dflt) &&
    !graphPlanarDecision (level13.getD i dflt)) = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 890 ∨ i = 891 ∨ i = 892 ∨ i = 893 ∨ i = 894 ∨ i = 895 ∨ i = 896 ∨ i = 897 ∨ i = 898 ∨ i = 899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [props13_890, props13_891, props13_892, props13_893, props13_894, props13_895, props13_896, props13_897, props13_898, props13_899]

end SymPlGH.Paper.Census
