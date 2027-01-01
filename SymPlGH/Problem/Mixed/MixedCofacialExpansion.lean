module

public import SymPlGH.Problem.Mixed.MixedTrianglePlanarExpansion
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing

/-!
# Cofaciality survives expanding the cyclic ternaries

A marker edge joins the two terminals in the original outer face.
The cycle expansion leaves that binary occurrence in place.
Removing the marker then gives a cofacial two-terminal drawing
with the original terminal names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles

open PlanarHom PlanarHom.MultiGraph
open scoped Classical

variable {V E R : Type} [Fintype V] [Fintype E] [Fintype R]
variable (src dst : E → V) (ports : R → Fin 3 → V)

private def markerEdgeEquiv (E A : Type) : ((E ⊕ Unit) ⊕ A) ≃ ((E ⊕ A) ⊕ Unit) where
  toFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr m) => .inr m
    | .inr a => .inl (.inr a)
  invFun
    | .inl (.inl e) => .inl (.inl e)
    | .inl (.inr a) => .inr a
    | .inr m => .inl (.inr m)
  left_inv := by rintro ((e | m) | a) <;> rfl
  right_inv := by rintro ((e | a) | m) <;> rfl

/-- Adding an edge between two outer cofacial vertices of the expanded graph keeps it planar. -/
theorem expandedGraph_withEdge_planar_of_outerCofacial
    (D : PlaneDrawing (incidenceGraph src dst ports)) {a b : V}
    (cofacial : D.OuterCofacial (.inl a) (.inl b)) (distinct : a ≠ b) :
    ((expandedGraph src dst ports).withEdge a b).Planar := by
  let start : E ⊕ Unit → V := Sum.elim src (fun _ => a)
  let finish : E ⊕ Unit → V := Sum.elim dst (fun _ => b)
  let marker := markerEdgeEquiv E (R × Fin 3)
  let before : IncidenceEquiv (incidenceGraph start finish ports)
      ((incidenceGraph src dst ports).withEdge (.inl a) (.inl b)) :=
    ⟨Equiv.refl _, marker, by rintro ((e | m) | p) <;> rfl, by rintro ((e | m) | p) <;> rfl⟩
  let after : IncidenceEquiv (expandedGraph start finish ports)
      ((expandedGraph src dst ports).withEdge a b) :=
    ⟨Equiv.refl _, marker, by rintro ((e | m) | p) <;> rfl, by rintro ((e | m) | p) <;> rfl⟩
  exact after.planar_iff.mp (expandedGraph_planar
    (before.planar_iff.mpr (cofacial.withEdge_planar (fun h => distinct (Sum.inl_injective h)))))

variable (pin : Bool ↪ V)

/-- The private vertices are exactly those outside the two original
exposed variables. The cycle edges keep their original incidences. -/
def expandedTwoTerminal : TwoTerminal {v : V // v ∉ Set.range pin} (IncidenceEdge E R) :=
  (expandedGraph src dst ports).reindex (orderedPortVertexEquiv pin).symm (Equiv.refl _)

/-- If the incidence graph has a plane drawing in which the two pins lie on the outer face, the
    expanded two-terminal graph is a planar edge gadget. -/
theorem expandedTwoTerminal_planar
    (D : PlaneDrawing (incidenceGraph src dst ports))
    (cofacial : D.OuterCofacial (.inl (pin false)) (.inl (pin true))) :
    TwoTerminal.PlanarEdgeGadget (expandedTwoTerminal src dst ports pin) := by
  let G := expandedTwoTerminal src dst ports pin
  let H := expandedGraph src dst ports
  let number := orderedPortVertexEquiv pin
  let marker : IncidenceEquiv (G.withEdge (.inl false) (.inl true))
      (H.withEdge (pin false) (pin true)) :=
    ⟨number, Equiv.refl _, by
      rintro (e | m)
      · exact (number.apply_symm_apply (H.src e)).symm
      · exact (orderedPortVertexEquiv_port pin false).symm, by
      rintro (e | m)
      · exact (number.apply_symm_apply (H.dst e)).symm
      · exact (orderedPortVertexEquiv_port pin true).symm⟩
  apply planarEdgeGadget_of_withEdge_planar G
  apply marker.planar_iff.mpr
  exact expandedGraph_withEdge_planar_of_outerCofacial src dst ports D cofacial
    (fun h => Bool.false_ne_true (pin.injective h))

end SymPlGH.MixedTriangles
