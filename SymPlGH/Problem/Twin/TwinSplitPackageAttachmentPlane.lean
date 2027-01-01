module

public import SymPlGH.Problem.Twin.TwinSplitRootedPackagePlane
public import PlanarHom.FisherRootedFamily

/-!
# Simultaneous planar attachment of twin moment packages

The vertex-path base has one vertex per original edge end. At each
such vertex, attach the same rooted moment package. The copied finite
rooted-family theorem supplies a plane drawing for all attachments,
including their loops and parallel edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The graph obtained by attaching one full package at every edge
end of the vertex-path base. The attachment construction keeps all
edge occurrences distinct. -/
def twinPackageAttachedGraph {V E : Type}
    {G : MultiGraph V E} (o : IncidencePathOrdering G)
    (package : TwinMomentPackage) :=
  (toPlanarHomGraph (twinBaseGraph o)).attachFamily
    (fun d : E × Bool => d)
    (fun _ => rootedTwinPackage package)

/-- A plane vertex-path base remains plane after all rooted packages
are attached at their designated edge ends. -/
theorem twinPackageAttachedGraph_planar {V E : Type}
    [Fintype V] [Fintype E] {G : MultiGraph V E}
    (o : IncidencePathOrdering G) (package : TwinMomentPackage)
    (hbase : (twinBaseGraph o).IsPlane) :
    (twinPackageAttachedGraph o package).Planar := by
  exact (toPlanarHomGraph_planar hbase).attachFamily
    (fun d : E × Bool => d)
    (fun _ => rootedTwinPackage package)
    (fun _ => rootedTwinPackage_planar package)

end SymPlGH.GHStatement
