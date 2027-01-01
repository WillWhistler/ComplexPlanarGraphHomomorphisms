module

public import SymPlGH.Source.ShapeOddBoundaryNumbering
public import SymPlGH.Source.ShapeOddBoundaryComponentRead

/-!
# Tag the original components with even local degrees

The tag is constant through a literal vertex row and across every
physical or added edge. An added root belongs to an unselected
component because its original vertex is odd.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.IncidenceOrdering

open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open scoped Classical

variable {v e : ℕ} {G : MultiGraph (Fin v) (Fin e)} (ordering : G.IncidenceOrdering)

/-- Connectivity of vertices by the edges of the original multigraph. -/
abbrev OriginalConnected (G : MultiGraph (Fin v) (Fin e)) := Relation.EqvGen (EndpointStep G.src G.dst)

/-- A component is selected precisely when it contains no odd vertex. -/
def allEvenComponentAt (x : Fin v) : Bool :=
  decide (¬ ∃ odd : ordering.OddVertex, OriginalConnected G x odd.val)

/-- The all-even tag of a vertex is true exactly when its component has no odd vertex. -/
@[simp] theorem allEvenComponentAt_eq_true (x : Fin v) :
    ordering.allEvenComponentAt x = true ↔ ¬ ∃ odd : ordering.OddVertex, OriginalConnected G x odd.val := by
  simp [allEvenComponentAt]

/-- A vertex has an odd component exactly when it is connected to an odd vertex. -/
@[simp] theorem allEvenComponentAt_eq_false (x : Fin v) :
    ordering.allEvenComponentAt x = false ↔ ∃ odd : ordering.OddVertex, OriginalConnected G x odd.val := by
  simp [allEvenComponentAt]

/-- The all-even tag is constant on components. -/
theorem allEvenComponentAt_constant {x y : Fin v} (connected : OriginalConnected G x y) :
    ordering.allEvenComponentAt x = ordering.allEvenComponentAt y := by
  apply Bool.eq_iff_iff.mpr
  simp only [ordering.allEvenComponentAt_eq_true]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨odd,reach⟩
    exact ⟨odd,.trans _ _ _ (.symm _ _ connected) reach⟩
  · rintro ⟨odd,reach⟩
    exact ⟨odd,.trans _ _ _ connected reach⟩

/-- Both ends of a dart have the same all-even tag. -/
theorem allEvenComponentAt_flip (d : Fin e × Bool) :
    ordering.allEvenComponentAt (G.dartVertex (d.1,!d.2)) =
      ordering.allEvenComponentAt (G.dartVertex d) := by
  apply ordering.allEvenComponentAt_constant
  rcases d with ⟨edge,side⟩
  cases side
  · exact .symm _ _ (.rel _ _ ⟨edge,rfl,rfl⟩)
  · exact .rel _ _ ⟨edge,rfl,rfl⟩

/-- Pull the original component tag to every flag of the expanded shape. -/
def numberedComponentTag (f : Fin ordering.numberedOddBoundaryShape.flag_count) : Bool :=
  ordering.allEvenComponentAt (ordering.originalVertexAtFlag (ordering.oddFlagRenumbering.symm f))

set_option backward.isDefEq.respectTransparency false in
/-- Original darts have the tag of their vertex. -/
@[simp] theorem numberedComponentTag_original (d : Fin e × Bool) :
    ordering.numberedComponentTag (ordering.packedOddDartNumber (.inl d.1,d.2)) =
      ordering.allEvenComponentAt (G.dartVertex d) := by
  unfold numberedComponentTag
  rw [← ordering.oddFlagRenumbering_expanded, Equiv.symm_apply_apply]
  unfold originalVertexAtFlag
  rw [Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Added darts have the tag of their vertex. -/
@[simp] theorem numberedComponentTag_added (x : ordering.OddVertex) (side : Bool) :
    ordering.numberedComponentTag (ordering.packedOddDartNumber (.inr x,side)) =
      ordering.allEvenComponentAt x.val := by
  unfold numberedComponentTag
  rw [← ordering.oddFlagRenumbering_expanded, Equiv.symm_apply_apply]
  unfold originalVertexAtFlag
  rw [Equiv.symm_apply_apply]
  rfl

end PlanarHom.MultiGraph.IncidenceOrdering
