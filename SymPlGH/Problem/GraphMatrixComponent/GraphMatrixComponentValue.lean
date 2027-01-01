module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentProduct

/-!
# Exact graph-matrix value factorization by connected components

Global colourings split into independent colourings of the canonical
component fibers, and the edge product splits over their retained
occurrences. This proves the algebraic component equation for every
finite graph code, including zero vertices, isolated vertices, loops
and repeated edges.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators


variable {n d : ℕ} {K : Type*} [CommSemiring K]

private theorem sum_prod_factorization
    {I : Type*} [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (f : (i : I) → A i → K) :
    (∑ x : (i : I) → A i, ∏ i, f i (x i)) =
      ∏ i, ∑ a : A i, f i a := by
  classical
  exact (Fintype.prod_sum f).symm

/-- Number an assignment on a component fiber. -/
noncomputable def componentLocalAssignmentsEquiv
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    (ComponentVertex edges root → Fin d) ≃
      (Fin (Fintype.card (ComponentVertex edges root)) → Fin d) where
  toFun family i := family ((componentVertexEquivFin edges root).symm i)
  invFun assignment vertex := assignment (componentVertexEquivFin edges root vertex)
  left_inv family := by
    funext vertex
    simp
  right_inv assignment := by
    funext i
    simp

/-- A component code sums over exactly its local vertex assignments. -/
theorem value_componentCode_eq_sum
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    value M (componentCode edges root) =
      ∑ family : ComponentVertex edges root → Fin d,
        edgeWeight M (componentEdges edges root)
          (componentLocalAssignmentsEquiv edges root family) := by
  rw [componentCode, value_ofEdges_eq_list]
  apply Fintype.sum_equiv
    (componentLocalAssignmentsEquiv (d := d) edges root).symm
  intro assignment
  simp

/-- The full graph-matrix partition function is the product of its
canonically extracted positive connected component codes. -/
theorem value_eq_prod_componentCodes
    (M : Fin d → Fin d → K)
    (edges : List (Fin n × Fin n)) :
    value M (ofEdges n edges) =
      ∏ root : ActiveComponentRoot edges,
        value M (componentCode edges root.val) := by
  classical
  let A : ActiveComponentRoot edges → Type :=
    fun root => ComponentVertex edges root.val → Fin d
  let f : (root : ActiveComponentRoot edges) → A root → K :=
    fun root family =>
      edgeWeight M (componentEdges edges root.val)
        (componentLocalAssignmentsEquiv edges root.val family)
  rw [value_ofEdges_eq_list]
  calc
    (∑ assignment : Fin n → Fin d,
        edgeWeight M edges assignment) =
      ∑ family : (root : ActiveComponentRoot edges) →
          ComponentVertex edges root.val → Fin d,
        ∏ root : ActiveComponentRoot edges,
          edgeWeight M (componentEdges edges root.val)
            (componentLocalAssignmentsEquiv edges root.val
              (family root)) := by
        apply Fintype.sum_equiv (componentAssignmentEquiv edges)
        intro assignment
        rw [edgeWeight_eq_prod_components]
        apply Finset.prod_congr rfl
        intro root _
        congr 1
    _ = ∏ root : ActiveComponentRoot edges,
          ∑ family : ComponentVertex edges root.val → Fin d,
            edgeWeight M (componentEdges edges root.val)
              (componentLocalAssignmentsEquiv edges root.val family) := by
        change (∑ family : (root : ActiveComponentRoot edges) → A root,
          ∏ root, f root (family root)) =
            ∏ root, ∑ family : A root, f root family
        exact sum_prod_factorization (A := A) f
    _ = ∏ root : ActiveComponentRoot edges,
          value M (componentCode edges root.val) := by
        apply Finset.prod_congr rfl
        intro root _
        exact (value_componentCode_eq_sum M edges root.val).symm

end SymPlGH.Problem.GraphMatrix
