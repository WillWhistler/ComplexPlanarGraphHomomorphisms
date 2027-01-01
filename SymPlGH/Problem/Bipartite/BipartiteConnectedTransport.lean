module

public import SymPlGH.Problem.Bipartite.BipartiteTypedWriter
public import SymPlGH.Statement.PlaneGraphConnectivityTransport

/-!
# Connectedness of the compiled typed graph

A proper bipartition reorients edges and bijectively numbers both
shores. The ordinary public form of the typed graph only shifts the
right-shore names, preserving edge occurrences. Each step preserves
the undirected edge-step relation.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.TwoSorted

noncomputable section

/-- The official two-sorted query remains connected whenever the
original public graph is connected. -/
theorem numberedPlaneInput_toOrdinary_preconnected
    (input : PlaneGraphInput)
    (side : Fin input.val.vertices → Bool)
    (hproper : IsProperSide input side)
    (hconnected : (input.val.toGraph
      (Classical.choose input.property)).Preconnected) :
    ((numberedPlaneInput input side hproper).toOrdinaryInput.val.toGraph
      (Classical.choose
        (numberedPlaneInput input side hproper).toOrdinaryInput.property)).Preconnected := by
  let graph := numberedCode input side
  let hvalid := numberedCode_valid input side hproper
  have htyped : (graph.toGraph hvalid).Preconnected := by
    rw [numberedCode_graph input side hproper]
    exact (hconnected.reorient (edgeFlip input side)).relabel
      (shoreNumbering input side).symm
      (numberedEdgeEquiv input side)
  have hnumbered : (graph.numberedGraph hvalid).Preconnected :=
    htyped.relabel finSumFinEquiv (Equiv.refl _)
  have hpublic :
      (graph.toOrdinaryCode.toGraph
        (graph.toOrdinaryCode_valid hvalid)).Preconnected :=
    hnumbered.edgeEquiv graph.edgeEquiv
      (graph.toOrdinaryCode_src hvalid)
      (graph.toOrdinaryCode_dst hvalid)
  exact hpublic

/-- The costed proper-side compiler preserves a connected source
promise on its official public query. -/
theorem properBipartiteTypedInput_preconnected
    (input : ProperBipartiteInput)
    (hconnected : (input.val.val.toGraph
      (Classical.choose input.val.property)).Preconnected) :
    ((properBipartiteTypedInput input).toOrdinaryInput.val.toGraph
      (Classical.choose
        (properBipartiteTypedInput input).toOrdinaryInput.property)).Preconnected :=
  numberedPlaneInput_toOrdinary_preconnected input.val
    (bipartiteSide input.val) input.property hconnected

end
end SymPlGH.GHStatement
