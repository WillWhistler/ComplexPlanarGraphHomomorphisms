module

public import SymPlGH.Problem.TwoSorted.TwoSortedBinaryPaletteTyped
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetPlane
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActivePrintedPlanarity

/-!
# The two-centre query in the official finite binary palette

All private right centres occur in printed edges. An old left vertex
occurs exactly when it is incident in the source graph. On that natural
input class, the two-table query is an official planar binary-CSP input.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Problem.GraphMatrix

/-- Each edge of the typed code joins the endpoints of the typed edge. -/
theorem graphCodeOfTypedLabelledEdges_edge_get
    {n m : ℕ} (edges : List ((Fin n × Fin m) × Bool))
    (i : Fin edges.length) :
    (graphCodeOfTypedLabelledEdges edges).edges.get
        (Fin.cast (by simp [graphCodeOfTypedLabelledEdges]) i) =
      ((edges.get i).1.1.val, (edges.get i).1.2.val) := by
  rcases i with ⟨j, hj⟩
  simp only [List.get_eq_getElem, Fin.val_cast]
  simp [graphCodeOfTypedLabelledEdges, List.getElem_map]

/-- The edge of the two-centre graph at slot `(e, k)` joins the chosen endpoint of source edge `e`
    to the chosen centre of `e`. -/
theorem gramTwoCentreGraphCode_edge_get
    (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) :
    (gramTwoCentreGraphCode source).edges.get
        (Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
          (finProdFinEquiv pair)) =
      ((if gramSlotSecondEndpoint pair.2 then
          (edgesOfCode source)[pair.1].2 else
          (edgesOfCode source)[pair.1].1).val,
       (finProdFinEquiv
          (pair.1, if gramSlotSecondCentre pair.2 then
            (1 : Fin 2) else (0 : Fin 2))).val) := by
  let i : Fin (gramTwoCentreTypedEdges source).length :=
    Fin.cast (gramTwoCentreTypedEdges_length source).symm
      (finProdFinEquiv pair)
  calc
    (gramTwoCentreGraphCode source).edges.get
        (Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
          (finProdFinEquiv pair)) =
      (graphCodeOfTypedLabelledEdges
          (gramTwoCentreTypedEdges source)).edges.get
        (Fin.cast (by simp [graphCodeOfTypedLabelledEdges]) i) := by
      congr 1
    _ = (((gramTwoCentreTypedEdges source).get i).1.1.val,
        ((gramTwoCentreTypedEdges source).get i).1.2.val) :=
      graphCodeOfTypedLabelledEdges_edge_get _ i
    _ = _ := congrArg (fun edge :
      ((Fin source.val.variableCount ×
        Fin ((edgesOfCode source).length * 2)) × Bool) =>
        (edge.1.1.val, edge.1.2.val))
      (gramTwoCentreTypedEdges_get source pair)

/-- The printed two-centre edge list has the official graph-code plane
promise whenever the source graph has its stated plane promise. -/
theorem gramTwoCentreTypedEdges_plane
    (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    ((graphCodeOfTypedLabelledEdges
      (gramTwoCentreTypedEdges source)).toGraph
      (graphCodeOfTypedLabelledEdges_valid
        (gramTwoCentreTypedEdges source))).IsPlane := by
  obtain ⟨hvalid, hplane⟩ :=
    gramTwoCentreGraphCode_plane source hsource
  simpa only [gramTwoCentreGraphCode,
    Subsingleton.elim hvalid
      (graphCodeOfTypedLabelledEdges_valid
        (gramTwoCentreTypedEdges source))] using hplane

/-- The fixed binary palette query on a plane two-centre graph. -/
noncomputable def gramTwoCentreOfficialBinaryCSPInput
    {l r : ℕ} (field : ExactFieldPresentation)
    (B C : Fin l → Fin r → field.K)
    (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    BinaryPlanarCSP.Statement.PlaneInput
      (twoBlockPresentation field B C) :=
  (typedEdgesPlaneInput (gramTwoCentreTypedEdges source)
    (gramTwoCentreTypedEdges_plane source hsource)).toLabelledBinaryCSPInput
      field B C (typedEdgeLabels (gramTwoCentreTypedEdges source))

end SymPlGH.TwoSorted
