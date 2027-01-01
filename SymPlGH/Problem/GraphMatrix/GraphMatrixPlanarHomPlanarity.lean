module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomMixedCode
public import PlanarHom.MixedPlanarCode
public import PlanarHom.PlanarTransport

/-!
# Incidence planarity of source graph queries

The checked local graph retains the source's vertices and individual edge
occurrences. Its binary-constraint incidence graph is the edge subdivision
of that multigraph, including loops, parallel edges and isolated vertices.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
namespace SymPlGH.Problem.GraphMatrix
open PlanarHom.Complexity

/-- Relabel source vertices and edge occurrences as the local checked graph.
The endpoint equations are exact, including self-loops. -/
noncomputable def GraphCode.localIncidenceEquiv (g : GraphCode) (valid : g.Valid) :
    PlanarHom.MultiGraph.IncidenceEquiv
      (g.toMultiGraph valid)
      (GraphCode.toLocalCode g valid).toPlanarHomMultiGraph := by
  let c := GraphCode.toLocalCode g valid
  have hv : c.val.variableCount = g.vertices := rfl
  have he : c.val.constraints.length = g.edges.length := by
    simp [c, GraphCode.toLocalCode, ofEdges, sourceEdges]
  refine {
    vertex := Fin.castOrderIso hv.symm
    edge := Fin.castOrderIso he.symm
    src_eq := ?_
    dst_eq := ?_ }
  · intro j
    apply Fin.ext
    simp [c, GraphCode.toLocalCode, ofEdges, sourceEdges,
      Code.toPlanarHomMultiGraph, PlanarHom.Complexity.GraphCode.toMultiGraph,
      SymPlGH.Problem.CSP.RawInstance.variableAt,
      SymPlGH.Problem.CSP.RawInstance.constraintAt,
      SymPlGH.Encoding.Table.boundedEntry, SymPlGH.Encoding.Table.entry]
  · intro j
    apply Fin.ext
    simp [c, GraphCode.toLocalCode, ofEdges, sourceEdges,
      Code.toPlanarHomMultiGraph, PlanarHom.Complexity.GraphCode.toMultiGraph,
      SymPlGH.Problem.CSP.RawInstance.variableAt,
      SymPlGH.Problem.CSP.RawInstance.constraintAt,
      SymPlGH.Encoding.Table.boundedEntry, SymPlGH.Encoding.Table.entry]

/-- A plane drawing of the source graph gives one of its local query. -/
theorem GraphCode.toLocalCode_planar (g : GraphCode) (valid : g.Valid)
    (h : (g.toMultiGraph valid).Planar) :
    (GraphCode.toLocalCode g valid).toPlanarHomMultiGraph.Planar :=
  (GraphCode.localIncidenceEquiv g valid).planar_iff.mp h

/-- Forgetting the unique binary label preserves the source drawing. -/
theorem MixedCode.toLocalCode_planar (g : MixedCode) (valid : g.Valid 1 0)
    (h : (g.toMultiGraph valid).Planar) :
    (MixedCode.toLocalCode g valid).toPlanarHomMultiGraph.Planar := by
  have hgraph : (g.underlying.toMultiGraph (g.underlying_valid valid)).Planar :=
    (g.underlyingIncidenceEquiv valid).planar_iff.mp h
  simpa only [MixedCode.toLocalCode, MixedCode.toGraphCode, MixedCode.underlying] using
    (GraphCode.toLocalCode_planar g.underlying (g.underlying_valid valid) hgraph)

end SymPlGH.Problem.GraphMatrix
