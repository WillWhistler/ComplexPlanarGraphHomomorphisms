module

public import SymPlGH.Diagram.CodeClosedEdgeCutWellFormed
public import SymPlGH.Diagram.CodeGlueFold
public import SymPlGH.Diagram.CodeBoundaryRelabel

/-!
# Splice a two-boundary numeric gadget into one closed edge

First cut the selected old edge into two ordered boundary legs. Put
the supplied two-boundary gadget beside it with its boundary order
reversed, then glue the two corresponding interface pairs. This is a
literal shape operation assembled from the well-formed
disjoint-union and complete-interface gluing constructors.

The planar embedding and bipartite shore conditions are additional
theorems. This structural constructor permits any well-formed gadget
with exactly two boundary labels, regardless of its vertex tensors.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- The complete two-pair interface after cutting one edge of a closed
host and adjoining a two-boundary gadget. -/
noncomputable def prepareClosedEdgeSplice
    (host : ShapeCode) (hhost : host.WellFormed)
    (hclosed : host.boundaryCount = 0)
    (selected : Fin host.flag_count)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (htwo : gadget.boundaryCount = 2) : InterfaceCode 0 2 where
  code := (host.cutEdge selected).disjointUnion gadget.reverseBoundary
  wellFormed :=
    disjointUnion_wellFormed
      (host.cutEdge_wellFormed hhost selected)
      (gadget.reverseBoundary_wellFormed hgadget)
  boundaryCount_eq := by
    simp [interfaceBoundaryCount, hclosed, htwo,
      ShapeCode.reverseBoundary]

/-- The actual closed numeric shape after both cut legs have been
paired with the two reversed gadget boundary legs. -/
noncomputable def spliceClosedEdge
    (host : ShapeCode) (hhost : host.WellFormed)
    (hclosed : host.boundaryCount = 0)
    (selected : Fin host.flag_count)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (htwo : gadget.boundaryCount = 2) : ShapeCode :=
  (prepareClosedEdgeSplice host hhost hclosed selected
    gadget hgadget htwo).glueInterface

/-- Splicing a gadget with two boundary points into an edge of a closed host gives a closed code. -/
@[simp] theorem spliceClosedEdge_boundaryCount
    (host : ShapeCode) (hhost : host.WellFormed)
    (hclosed : host.boundaryCount = 0)
    (selected : Fin host.flag_count)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (htwo : gadget.boundaryCount = 2) :
    (spliceClosedEdge host hhost hclosed selected
      gadget hgadget htwo).boundaryCount = 0 := by
  unfold spliceClosedEdge
  exact (prepareClosedEdgeSplice host hhost hclosed selected
    gadget hgadget htwo).glueInterface_boundaryCount

end SymPlGH.Diagram.ShapeCode
