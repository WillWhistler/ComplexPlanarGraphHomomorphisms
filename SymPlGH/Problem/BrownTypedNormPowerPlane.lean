module

public import SymPlGH.Problem.BrownTypedNormCode
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveIsolateCountProgram
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import SymPlGH.Problem.TwoSorted.TwoSortedBinaryPaletteTyped
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import SymPlGH.Problem.TwoSorted.TwoSortedPendant
public import PlanarHom.MixedLabelExpansionPlanarity

/-!
# Plane preservation for cubic-label edge expansion

The labelled typed graph is viewed as a two-label mixed graph. The
fixed word `[0,0,0]` replaces each cubic edge, while `[0]` retains
each ordinary edge. The copied occurrence-replication theorem gives
a plane drawing for the expanded edge list, including loops and
repeated occurrences in the source graph.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.FiniteLabelWordLookupMachines

/-- The mixed code of a list of typed labelled edges. -/
def typedEdgesMixedCode {n m : ℕ}
    (edges : List ((Fin n × Fin m) × Bool)) : MixedCode where
  vertices := n + m
  edges := edges.map fun edge =>
    (edge.1.1.val, n + edge.1.2.val, if edge.2 then 1 else 0)
  unaries := []

/-- The underlying code of the typed edges mixed code is the plain code of the graph built from the
    typed edges. -/
theorem typedEdgesMixedCode_underlying {n m : ℕ}
    (edges : List ((Fin n × Fin m) × Bool)) :
    (typedEdgesMixedCode edges).underlying =
      (graphCodeOfTypedLabelledEdges edges).toOrdinaryCode.toPlanarHomCode := by
  simp [typedEdgesMixedCode, MixedCode.underlying,
    GraphCode.toOrdinaryCode, graphCodeOfTypedLabelledEdges,
    GraphCode.toPlanarHomCode, List.map_map, Function.comp_def]

/-- The mixed code of a typed edge list is valid. -/
theorem typedEdgesMixedCode_valid {n m : ℕ}
    (edges : List ((Fin n × Fin m) × Bool)) :
    (typedEdgesMixedCode edges).Valid 2 0 := by
  constructor
  · intro edge hedge
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp hedge
    rcases original with ⟨⟨left, right⟩, label⟩
    cases label <;> simp [typedEdgesMixedCode] <;> omega
  · intro unary hunary
    cases hunary

/-- The typed edges mixed code is planar valid. -/
theorem typedEdgesMixedCode_planarValid {n m : ℕ}
    (edges : List ((Fin n × Fin m) × Bool))
    (hplane : ((graphCodeOfTypedLabelledEdges edges).toGraph
      (graphCodeOfTypedLabelledEdges_valid edges)).IsPlane) :
    (typedEdgesMixedCode edges).PlanarValid 2 0 := by
  let g := graphCodeOfTypedLabelledEdges edges
  have hordinary :
      (g.toOrdinaryCode.toGraph
        (g.toOrdinaryCode_valid (graphCodeOfTypedLabelledEdges_valid edges))).IsPlane :=
    (g.toOrdinaryCode_isPlane_iff
      (graphCodeOfTypedLabelledEdges_valid edges)).mpr hplane
  constructor
  · exact typedEdgesMixedCode_valid edges
  · rw [typedEdgesMixedCode_underlying]
    exact (g.toOrdinaryCode.toPlanarHomCode_planarValid_iff).mpr
      ⟨g.toOrdinaryCode_valid (graphCodeOfTypedLabelledEdges_valid edges),
        hordinary⟩

end SymPlGH.TwoSorted
