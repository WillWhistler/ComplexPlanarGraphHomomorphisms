module

public import SymPlGH.Problem.Binary.BinaryMixedHolantSymmetricPorts

/-!
# Canonical source-paid incidence order for symmetric mixed Holant

The public graph's edge list determines a canonical numeric scope at
each vertex: source ends in edge order, followed by target ends in edge
order. A loop occurs in both halves. Symmetry makes this order equivalent
to the arbitrary semantic port equivalence.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open scoped Classical

/-- Source-end edge IDs at a numeric vertex, in public edge order. -/
def binaryMixedSourceEdges (graph : GraphCode) (vertex : ℕ) :
    List (Fin graph.edges.length) :=
  (List.finRange graph.edges.length).filter fun edge =>
    decide ((graph.edges.get edge).1 = vertex)

/-- Target-end edge IDs at a numeric vertex, in public edge order. -/
def binaryMixedTargetEdges (graph : GraphCode) (vertex : ℕ) :
    List (Fin graph.edges.length) :=
  (List.finRange graph.edges.length).filter fun edge =>
    decide ((graph.edges.get edge).2 = vertex)

/-- Canonical ordered local edge occurrences. A loop occurs twice. -/
def binaryMixedCanonicalScope (graph : GraphCode) (vertex : ℕ) :
    List (Fin graph.edges.length) :=
  binaryMixedSourceEdges graph vertex ++
    binaryMixedTargetEdges graph vertex

private theorem length_filter_finRange_eq_card {n : ℕ}
    (predicate : Fin n → Bool) :
    ((List.finRange n).filter predicate).length =
      (Finset.univ.filter fun index : Fin n => predicate index = true).card := by
  classical
  have hnodup : ((List.finRange n).filter predicate).Nodup :=
    (List.nodup_finRange n).filter predicate
  rw [← List.toFinset_card_of_nodup hnodup,
    List.toFinset_filter, List.toFinset_finRange]

/-- The canonical scope has precisely the graph degree, including two
occurrences at each loop and an empty scope at each isolate. -/
theorem binaryMixedCanonicalScope_length
    (graph : GraphCode) (hvalid : graph.Valid)
    (vertex : Fin graph.vertices) :
    (binaryMixedCanonicalScope graph vertex.val).length =
      (graph.toGraph hvalid).degree vertex := by
  classical
  rw [binaryMixedCanonicalScope, List.length_append,
    binaryMixedSourceEdges, binaryMixedTargetEdges,
    length_filter_finRange_eq_card,
    length_filter_finRange_eq_card]
  simp only [MultiGraph.degree]
  congr 1
  · apply congrArg Finset.card
    ext edge
    simp [GraphCode.toGraph, Fin.ext_iff]
  · apply congrArg Finset.card
    ext edge
    simp [GraphCode.toGraph, Fin.ext_iff]

end SymPlGH.GHStatement
