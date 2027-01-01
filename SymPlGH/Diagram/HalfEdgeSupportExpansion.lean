module

public import SymPlGH.Diagram.HalfEdge
public import Mathlib.Tactic

/-!
# Filtering a finite Holant sum by local tensor support

When each vertex tensor is a weight guarded by a local condition, the
global value is exactly the sum over edge-compatible flag assignments
that satisfy every local condition. This keeps the free-circle factor
and the open boundary condition visible. Fixed-pairing curve colouring
uses this identity before reindexing the surviving assignments by
their curve colours.
-/

@[expose] public section

namespace SymPlGH.Diagram.HalfEdge

open scoped BigOperators
open scoped Classical

variable {R : Type} [CommSemiring R] {d : ℕ}
variable {Boundary : Type} [Fintype Boundary] [DecidableEq Boundary]

/-- The product of supported local tensors is the product of their
weights exactly when every local support condition holds. -/
theorem assignmentWeight_eq_if_localSupport
    (diagram : HalfEdge R d Boundary)
    (condition : (vertex : diagram.Vertex) →
      Assignment d (diagram.arity vertex) → Prop)
    (weight : (vertex : diagram.Vertex) →
      Assignment d (diagram.arity vertex) → R)
    (hloc : ∀ vertex row,
      diagram.signature vertex row =
        if condition vertex row then weight vertex row else 0)
    (flagAssignment : diagram.FlagAssignment) :
    diagram.assignmentWeight flagAssignment =
      if ∀ vertex,
          condition vertex (diagram.vertexAssignment flagAssignment vertex)
      then ∏ vertex,
        weight vertex (diagram.vertexAssignment flagAssignment vertex)
      else 0 := by
  classical
  by_cases hall : ∀ vertex,
      condition vertex (diagram.vertexAssignment flagAssignment vertex)
  · rw [ite_eq_left hall]
    unfold HalfEdge.assignmentWeight
    apply Finset.prod_congr rfl
    intro vertex _
    rw [hloc]
    exact ite_eq_left (hall vertex)
  · rw [ite_eq_right hall]
    obtain ⟨vertex, hbad⟩ := not_forall.mp hall
    unfold HalfEdge.assignmentWeight
    apply Finset.prod_eq_zero (Finset.mem_univ vertex)
    rw [hloc]
    exact ite_eq_right hbad

end SymPlGH.Diagram.HalfEdge
