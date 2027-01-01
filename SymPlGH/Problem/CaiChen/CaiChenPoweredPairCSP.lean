module

public import SymPlGH.Problem.Degree.DegreeWeighted
public import SymPlGH.Problem.CSP
public import Mathlib.Algebra.BigOperators.Fin

/-!
# A native CSP instance for the powered pair matrix

Each graph vertex has an `n`-tuple of colour variables. Each edge
occurrence has one private colour variable, one source-table
constraint at its first endpoint, and `power` source-table constraints
at its second endpoint. The construction is semantic; a numbered code
and its polynomial-time printer are separate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators

variable {K : Type} [CommSemiring K]
variable {V E : Type} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]
variable {d n : ℕ}

/-- Assignments of the CSP variables split into graph-vertex tuples
and edge-private colours. -/
def poweredPairAssignmentEquiv :
    (((V × Fin n) ⊕ E) → Fin d) ≃
      (V → Fin n → Fin d) × (E → Fin d) :=
  (Equiv.sumArrowEquivProdArrow (V × Fin n) E (Fin d)).trans
    (Equiv.prodCongr
      (Equiv.curry V (Fin n) (Fin d)) (Equiv.refl _))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The powered pair assignment equivalence reads the vertex part at `(vertex, port)` from the
    assignment. -/
@[simp] theorem poweredPairAssignmentEquiv_vertex
    (assignment : ((V × Fin n) ⊕ E) → Fin d)
    (vertex : V) (port : Fin n) :
    (poweredPairAssignmentEquiv (V := V) (E := E)
      (n := n) (d := d) assignment).1 vertex port =
        assignment (Sum.inl (vertex, port)) := rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The powered pair assignment equivalence reads the edge part at an edge from the assignment. -/
@[simp] theorem poweredPairAssignmentEquiv_edge
    (assignment : ((V × Fin n) ⊕ E) → Fin d)
    (edge : E) :
    (poweredPairAssignmentEquiv (V := V) (E := E)
      (n := n) (d := d) assignment).2 edge =
        assignment (Sum.inr edge) := rfl

end SymPlGH.Problem.CaiChen
