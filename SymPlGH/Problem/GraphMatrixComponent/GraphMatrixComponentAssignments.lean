module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentSubcode

/-!
# Splitting assignments across graph components

The bounded-path root partitions every declared vertex, including
isolated vertices. A global colouring is exactly a family of local
colourings indexed by the active roots. This finite equivalence is
the assignment side of graph-matrix value factorization.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

variable {n d : ℕ}

/-- The roots of the active components of a graph. -/
abbrev ActiveComponentRoot
    (edges : List (Fin n × Fin n)) :=
  { root : Fin n // root ∈ activeComponentRoots edges }

/-- The component root of every vertex is an active component root. -/
theorem edgeComponentRoot_active
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    edgeComponentRoot edges vertex ∈ activeComponentRoots edges :=
  Finset.mem_image.mpr ⟨vertex, Finset.mem_univ _, rfl⟩

/-- Split a global assignment by the exact vertex fibers of the
canonical roots. The inverse places each local assignment back at
its original global vertex. -/
def componentAssignmentEquiv
    (edges : List (Fin n × Fin n)) :
    (Fin n → Fin d) ≃
      ((root : ActiveComponentRoot edges) →
        ComponentVertex edges root.val → Fin d) where
  toFun assignment root vertex := assignment vertex.val
  invFun family vertex :=
    family ⟨edgeComponentRoot edges vertex,
      edgeComponentRoot_active edges vertex⟩ ⟨vertex, rfl⟩
  left_inv assignment := by
    funext vertex
    rfl
  right_inv family := by
    funext root vertex
    rcases root with ⟨r, hr⟩
    rcases vertex with ⟨v, hv⟩
    dsimp at hv ⊢
    subst r
    rfl

/-- The component assignment equivalence restricts the assignment to the component. -/
@[simp] theorem componentAssignmentEquiv_apply
    (edges : List (Fin n × Fin n))
    (assignment : Fin n → Fin d)
    (root : ActiveComponentRoot edges)
    (vertex : ComponentVertex edges root.val) :
    componentAssignmentEquiv edges assignment root vertex =
      assignment vertex.val := rfl

end SymPlGH.Problem.GraphMatrix
