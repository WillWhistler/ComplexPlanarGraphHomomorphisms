module

public import SymPlGH.Problem.Twin.TwinSplitPackageAttachmentPlane
public import SymPlGH.Problem.Twin.TwinSplitExpandedGraph
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# The physical twin-splitting graph is plane

Simultaneous rooted attachment gives a plane graph with a convenient
sum-indexed vertex and edge type. Relabelling those occurrences yields
the exact graph used by the twin-splitting value theorem. The four
edge families and every copy of every loop are preserved bijectively.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The host endpoint is package position zero; private vertices are
the successive remaining positions. -/
def twinAttachedVertexEquiv {E : Type}
    (package : TwinMomentPackage) :
    ((E × Bool) ⊕
      (Σ _ : E × Bool, Fin package.evenDegrees.length)) ≃
        TwinExpandedVertex (E := E) package where
  toFun
    | .inl d => (d, 0)
    | .inr ⟨d, i⟩ => (d, i.succ)
  invFun
    | (d, p) => Fin.cases (.inl d) (fun i => .inr ⟨d, i⟩) p
  left_inv := by
    rintro (d | ⟨d, i⟩) <;> rfl
  right_inv := by
    rintro ⟨d, p⟩
    induction p using Fin.induction with
    | zero => rfl
    | succ i _ => rfl

/-- Every attachment edge has one exact counterpart among the four
edge families of the explicit physical expansion. -/
def twinAttachedEdgeEquiv {V E : Type}
    {G : MultiGraph V E} (o : IncidencePathOrdering G)
    (package : TwinMomentPackage) :
    ((E ⊕ (Σ v : V, Fin (o.tailLength v))) ⊕
      (Σ _ : E × Bool,
        Fin package.evenDegrees.length ⊕
          TwinPackageLoopEdge package)) ≃
      TwinExpandedEdge package o where
  toFun
    | .inl (.inl e) => .inl e
    | .inl (.inr path) => .inr (.inr (.inr path))
    | .inr ⟨d, .inl i⟩ => .inr (.inl (d, i))
    | .inr ⟨d, .inr loop⟩ => .inr (.inr (.inl ⟨d, loop⟩))
  invFun
    | .inl e => .inl (.inl e)
    | .inr (.inl (d, i)) => .inr ⟨d, .inl i⟩
    | .inr (.inr (.inl ⟨d, loop⟩)) => .inr ⟨d, .inr loop⟩
    | .inr (.inr (.inr path)) => .inl (.inr path)
  left_inv := by
    rintro ((e | path) | ⟨d, (i | loop)⟩) <;> rfl
  right_inv := by
    intro e
    cases e with
    | inl e => rfl
    | inr rest =>
      cases rest with
      | inl pair => rcases pair with ⟨d, i⟩; rfl
      | inr more =>
        cases more with
        | inl loop => rcases loop with ⟨d, loop⟩; rfl
        | inr path => rfl

/-- Attaching a package at `d` sends each rooted path position to the
same position in the explicit expanded-graph vertex type. -/
private theorem twinAttachedVertex_position {E : Type}
    (package : TwinMomentPackage) (d : E × Bool)
    (p : Fin (package.evenDegrees.length + 1)) :
    twinAttachedVertexEquiv package
      (PlanarHom.MultiGraph.attachFamilyVertex
        (fun d : E × Bool => d) d
        ((rootedPackagePositionEquiv.{0}
          package.evenDegrees.length).symm p)) = (d, p) := by
  induction p using Fin.induction with
  | zero => rfl
  | succ i _ => rfl

/-- Relabelling the attached host and private vertices gives exactly
the four-family graph used in the value calculation. -/
theorem twinPackageAttached_relabel_eq_expanded {V E : Type}
    {G : MultiGraph V E} (o : IncidencePathOrdering G)
    (package : TwinMomentPackage) :
    (fromPlanarHomGraph (twinPackageAttachedGraph o package)).relabel
        (twinAttachedVertexEquiv package)
        (twinAttachedEdgeEquiv o package) =
      twinExpandedGraph package o := by
  apply congrArg₂ MultiGraph.mk
  · funext edge
    cases edge with
    | inl e =>
      simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
        twinExpandedGraph, twinAttachedEdgeEquiv,
        twinAttachedVertexEquiv]
      rfl
    | inr rest =>
      cases rest with
      | inl path =>
        rcases path with ⟨d, i⟩
        simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
          twinExpandedGraph, twinAttachedEdgeEquiv,
          twinAttachedVertexEquiv, rootedTwinPackage,
          rootedPackagePath, rootedPackagePositionEquiv]
        change twinAttachedVertexEquiv package
          (PlanarHom.MultiGraph.attachFamilyVertex
            (fun d : E × Bool => d) d
            ((rootedPackagePositionEquiv.{0}
              package.evenDegrees.length).symm
              (PlanarHom.Fisher.pathSource i))) =
            (d, i.castSucc)
        rw [twinAttachedVertex_position]
        congr 1
      | inr more =>
        cases more with
        | inl loop =>
          rcases loop with ⟨d, position, copy⟩
          simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
            twinExpandedGraph, twinAttachedEdgeEquiv,
            twinAttachedVertexEquiv, rootedTwinPackage,
            rootedPackagePath, rootedPackagePositionEquiv]
          change twinAttachedVertexEquiv package
            (PlanarHom.MultiGraph.attachFamilyVertex
              (fun d : E × Bool => d) d
              ((rootedPackagePositionEquiv.{0}
                package.evenDegrees.length).symm position)) =
              (d, position)
          exact twinAttachedVertex_position package d position
        | inr path =>
          rcases path with ⟨v, i⟩
          simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
            twinExpandedGraph, twinAttachedEdgeEquiv,
            twinAttachedVertexEquiv, twinBaseGraph]
  · funext edge
    cases edge with
    | inl e =>
      simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
        twinExpandedGraph, twinAttachedEdgeEquiv,
        twinAttachedVertexEquiv]
      rfl
    | inr rest =>
      cases rest with
      | inl path =>
        rcases path with ⟨d, i⟩
        simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
          twinExpandedGraph, twinAttachedEdgeEquiv,
          twinAttachedVertexEquiv, rootedTwinPackage,
          rootedPackagePath, rootedPackagePositionEquiv]
        change twinAttachedVertexEquiv package
          (PlanarHom.MultiGraph.attachFamilyVertex
            (fun d : E × Bool => d) d
            ((rootedPackagePositionEquiv.{0}
              package.evenDegrees.length).symm
              (PlanarHom.Fisher.pathTarget i))) =
            (d, i.succ)
        rw [twinAttachedVertex_position]
        congr 1
      | inr more =>
        cases more with
        | inl loop =>
          rcases loop with ⟨d, position, copy⟩
          simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
            twinExpandedGraph, twinAttachedEdgeEquiv,
            twinAttachedVertexEquiv, rootedTwinPackage,
            rootedPackagePath, rootedPackagePositionEquiv]
          change twinAttachedVertexEquiv package
            (PlanarHom.MultiGraph.attachFamilyVertex
              (fun d : E × Bool => d) d
              ((rootedPackagePositionEquiv.{0}
                package.evenDegrees.length).symm position)) =
              (d, position)
          exact twinAttachedVertex_position package d position
        | inr path =>
          rcases path with ⟨v, i⟩
          simp [MultiGraph.relabel, fromPlanarHomGraph, toPlanarHomGraph,
            PlanarHom.MultiGraph.attachFamily,
            PlanarHom.MultiGraph.attachFamilyVertex,
            PlanarHom.MultiGraph.addIndexedLoops,
            PlanarHom.MultiGraph.reindex,
            PlanarHom.Fisher.pointPath, twinPackageAttachedGraph,
            twinExpandedGraph, twinAttachedEdgeEquiv,
            twinAttachedVertexEquiv, twinBaseGraph]

/-- A plane drawing of the vertex-path base extends to the complete
physical graph, including all package paths and loops. -/
theorem twinExpandedGraph_plane_of_base {V E : Type}
    [Fintype V] [Fintype E] {G : MultiGraph V E}
    (o : IncidencePathOrdering G) (package : TwinMomentPackage)
    (hbase : (twinBaseGraph o).IsPlane) :
    (twinExpandedGraph package o).IsPlane := by
  rw [← twinPackageAttached_relabel_eq_expanded]
  exact (fromPlanarHomGraph_isPlane
    (twinPackageAttachedGraph_planar o package hbase)).relabel
      (twinAttachedVertexEquiv package)
      (twinAttachedEdgeEquiv o package)

end SymPlGH.GHStatement
