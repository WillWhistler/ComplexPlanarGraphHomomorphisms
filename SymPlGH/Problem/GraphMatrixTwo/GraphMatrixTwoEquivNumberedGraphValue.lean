module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivTypedGraphValue
public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents

/-!
# Number the class graph for BG Lemma 10

An arbitrary finite equivalence numbers the two quotient-class shores.
The graph code records exactly one ordered edge per weighted-CSP
variable. Its partition function is the canonical weighted-CSP sum.
This is a finite semantic code.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

variable {n k l : ℕ}

/-- Number the abstract left and right quotient-class vertices. -/
noncomputable def twoEquivVertexEquivFin
    (first second : Setoid (Fin n)) :
    (Quotient first ⊕ Quotient second) ≃
      Fin (Fintype.card (Quotient first ⊕ Quotient second)) :=
  Fintype.equivFin _

/-- One numbered graph edge for each source variable occurrence. -/
noncomputable def twoEquivNumberedEdges
    (first second : Setoid (Fin n)) :
    List (Fin (Fintype.card (Quotient first ⊕ Quotient second)) ×
      Fin (Fintype.card (Quotient first ⊕ Quotient second))) :=
  List.ofFn fun v : Fin n =>
    let edge := twoEquivClassEdge first second v
    (twoEquivVertexEquivFin first second edge.1,
      twoEquivVertexEquivFin first second edge.2)

/-- There are `n` numbered edges. -/
@[simp] theorem twoEquivNumberedEdges_length
    (first second : Setoid (Fin n)) :
    (twoEquivNumberedEdges first second).length = n := by
  simp [twoEquivNumberedEdges]

end SymPlGH.Problem.GraphMatrix
