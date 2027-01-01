module

public import SymPlGH.Geometry.PlaneRowsEdge
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge

/-!
# Two consecutive ports on one face of plane rows

A connected graph with an ordered-boundary drawing has plane rotation rows
in which two consecutive ports have darts on one face. The rows come from
the drawing with one more edge between the two ports
(`OrderedBoundaryDrawing.addAdjacentEdge`), a plane rotation system of
that graph (`exists_planeRows`) and the deletion of the added edge
(`EdgeDeletion.deleteRows_plane`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour

/-- **Two consecutive ports of an ordered-boundary drawing lie on one face
of some plane rotation rows.** -/
theorem exists_planeRows_adjacentPorts {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : MultiGraph (Fin n ⊕ V) E) (D : OrderedBoundaryDrawing G)
    (i : Fin (n - 1)) (connected : ∀ a b, G.componentSetoid Finset.univ a b)
    (atSource : ∃ a : Dart E, (G.dartPair a).1 = .inl (Fisher.pathSource i))
    (atTarget : ∃ a : Dart E, (G.dartPair a).1 = .inl (Fisher.pathTarget i)) :
    ∃ R : RotationRows G, (rotationSystem R).planarEulerMeasure = 0 ∧
      ∃ a b : Dart E, (G.dartPair a).1 = .inl (Fisher.pathSource i) ∧
        (G.dartPair b).1 = .inl (Fisher.pathTarget i) ∧ R.facePerm.SameCycle a b := by
  have plane : (G.withEdge (.inl (Fisher.pathSource i)) (.inl (Fisher.pathTarget i))).Planar :=
    ⟨(D.addAdjacentEdge i).drawing⟩
  obtain ⟨R, hR⟩ := exists_planeRows _ plane
  have huv : (Sum.inl (Fisher.pathSource i) : Fin n ⊕ V) ≠ .inl (Fisher.pathTarget i) := by
    intro h
    exact (Fisher.pathSource_lt_target i).ne (Sum.inl_injective h)
  exact ⟨_, EdgeDeletion.deleteRows_plane G _ _ R hR huv connected atSource atTarget⟩

end SymPlGH
