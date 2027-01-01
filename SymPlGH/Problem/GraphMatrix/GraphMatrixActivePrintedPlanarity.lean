module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveVertexPrintedCode
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetPlane

/-!
# Planarity after deleting declared isolated graph vertices

The printed active code keeps every edge occurrence and injects its
numbered vertices into the old carrier. Restricting a source drawing
along these maps gives the compact code its own plane drawing.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.TwoSorted
open PlanarCounting.Statement

private def printedVertexMap {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    Fin (printedActiveVertices edges).length → Fin n :=
  fun v => (printedActiveEquiv edges).symm v |>.val

private theorem printedVertexMap_injective {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    Function.Injective (printedVertexMap edges) :=
  Subtype.val_injective.comp (printedActiveEquiv edges).symm.injective

private theorem list_get_cast_of_eq {α : Type} {xs ys : List α}
    (h : xs = ys) (i : Fin xs.length) :
    ys.get (Fin.cast (congrArg List.length h) i) = xs.get i := by
  subst ys
  rfl

private def printedEdgeMap (source : Code) :
    Fin (edgesOfCode (printedActiveCode source)).length ≃
      Fin (edgesOfCode source).length :=
  finCongr (by
    calc
      (edgesOfCode (printedActiveCode source)).length =
          (printedActiveEdges (edgesOfCode source)).length :=
        congrArg List.length (printedActiveCode_edges source)
      _ = (edgesOfCode source).length := by
        simp only [printedActiveEdges, List.length_map,
          List.length_attach])

private theorem printedActiveEdges_get_generic {n : ℕ}
    (edges : List (Fin n × Fin n)) (i : Fin edges.length) :
    (printedActiveEdges edges).get
        (Fin.cast (by simp [printedActiveEdges]) i) =
      (printedActiveEquiv edges
        ⟨(edges.get i).1, edge_left_active _ _ (List.get_mem edges i)⟩,
       printedActiveEquiv edges
        ⟨(edges.get i).2, edge_right_active _ _ (List.get_mem edges i)⟩) := by
  rcases i with ⟨j, hj⟩
  simp only [List.get_eq_getElem, Fin.val_cast]
  simp [printedActiveEdges, List.getElem_map, List.getElem_attach]

private theorem printedActiveEdges_get_fst (source : Code)
    (e : Fin (edgesOfCode (printedActiveCode source)).length) :
    ((edgesOfCode (printedActiveCode source)).get e).1.val =
      (printedActiveEquiv (edgesOfCode source)
        ⟨((edgesOfCode source).get (printedEdgeMap source e)).1,
          edge_left_active _ _
            (List.get_mem (edgesOfCode source) (printedEdgeMap source e))⟩).val := by
  have hlist := congrArg (fun p => p.1.val)
    (list_get_cast_of_eq (printedActiveCode_edges source) e)
  have hgeneric := congrArg (fun p => p.1.val)
    (printedActiveEdges_get_generic (edgesOfCode source)
      (printedEdgeMap source e))
  calc
    _ = ((printedActiveEdges (edgesOfCode source)).get
        (Fin.cast (congrArg List.length
          (printedActiveCode_edges source)) e)).1.val := hlist.symm
    _ = ((printedActiveEdges (edgesOfCode source)).get
        (Fin.cast (by simp [printedActiveEdges])
          (printedEdgeMap source e))).1.val := by
      congr 1
    _ = _ := hgeneric

private theorem printedActiveEdges_get_snd (source : Code)
    (e : Fin (edgesOfCode (printedActiveCode source)).length) :
    ((edgesOfCode (printedActiveCode source)).get e).2.val =
      (printedActiveEquiv (edgesOfCode source)
        ⟨((edgesOfCode source).get (printedEdgeMap source e)).2,
          edge_right_active _ _
            (List.get_mem (edgesOfCode source) (printedEdgeMap source e))⟩).val := by
  have hlist := congrArg (fun p => p.2.val)
    (list_get_cast_of_eq (printedActiveCode_edges source) e)
  have hgeneric := congrArg (fun p => p.2.val)
    (printedActiveEdges_get_generic (edgesOfCode source)
      (printedEdgeMap source e))
  calc
    _ = ((printedActiveEdges (edgesOfCode source)).get
        (Fin.cast (congrArg List.length
          (printedActiveCode_edges source)) e)).2.val := hlist.symm
    _ = ((printedActiveEdges (edgesOfCode source)).get
        (Fin.cast (by simp [printedActiveEdges])
          (printedEdgeMap source e))).2.val := by
      congr 1
    _ = _ := hgeneric

private theorem printedGraph_src (source : Code)
    (e : Fin (edgesOfCode (printedActiveCode source)).length) :
    (gramSourceGraph source).src (printedEdgeMap source e) =
      printedVertexMap (edgesOfCode source)
        ((gramSourceGraph (printedActiveCode source)).src e) := by
  have hget := printedActiveEdges_get_fst source e
  have hleft :
      ((edgesOfCode (printedActiveCode source)).get e).1 =
        printedActiveEquiv (edgesOfCode source)
          ⟨((edgesOfCode source).get (printedEdgeMap source e)).1,
            edge_left_active _ _
              (List.get_mem (edgesOfCode source) (printedEdgeMap source e))⟩ :=
    Fin.ext hget
  change ((edgesOfCode source).get (printedEdgeMap source e)).1 =
    ((printedActiveEquiv (edgesOfCode source)).symm
      ((edgesOfCode (printedActiveCode source)).get e).1).val
  rw [hleft]
  simp

private theorem printedGraph_dst (source : Code)
    (e : Fin (edgesOfCode (printedActiveCode source)).length) :
    (gramSourceGraph source).dst (printedEdgeMap source e) =
      printedVertexMap (edgesOfCode source)
        ((gramSourceGraph (printedActiveCode source)).dst e) := by
  have hget := printedActiveEdges_get_snd source e
  have hright :
      ((edgesOfCode (printedActiveCode source)).get e).2 =
        printedActiveEquiv (edgesOfCode source)
          ⟨((edgesOfCode source).get (printedEdgeMap source e)).2,
            edge_right_active _ _
              (List.get_mem (edgesOfCode source) (printedEdgeMap source e))⟩ :=
    Fin.ext hget
  change ((edgesOfCode source).get (printedEdgeMap source e)).2 =
    ((printedActiveEquiv (edgesOfCode source)).symm
      ((edgesOfCode (printedActiveCode source)).get e).2).val
  rw [hright]
  simp

/-- Deleting isolated vertices from the public code preserves the plane
promise while retaining all loops and repeated edge occurrences. -/
theorem printedActiveCode_planar (source : Code)
    (hsource : source.toPlanarHomMultiGraph.Planar) :
    (printedActiveCode source).toPlanarHomMultiGraph.Planar := by
  have hbase : (gramSourceGraph source).Planar :=
    gramSourceGraph_planar source hsource
  have hcompact : (gramSourceGraph (printedActiveCode source)).Planar :=
    planarHom_of_injectiveGraphMap hbase
      (printedVertexMap (edgesOfCode source))
      (printedEdgeMap source)
      (printedVertexMap_injective (edgesOfCode source))
      (printedEdgeMap source).injective
      (printedGraph_src source) (printedGraph_dst source)
  exact (gramSourceGraphIncidenceEquiv (printedActiveCode source)).planar_iff.mpr
    hcompact

end SymPlGH.Problem.GraphMatrix
