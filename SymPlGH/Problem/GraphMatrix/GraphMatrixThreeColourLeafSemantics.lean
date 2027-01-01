module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourChoiceSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenters
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Private leaves on a graph independent-set source

The graph has one old vertex per source vertex and `t` private leaves
per old vertex. The finite vertex type is a sum, flattened only at the
public graph-code boundary. Source loops and repeated edge occurrences
remain in the old-edge block unchanged.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Flatten old vertices followed by all private leaf vertices. -/
def privateLeafVertexEquiv (n t : ℕ) :
    Fin n ⊕ (Fin n × Fin t) ≃ Fin (n + n * t) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- An old vertex in the graph with private leaves. -/
def privateLeafOldVertex {n t : ℕ} (vertex : Fin n) :
    Fin (n + n * t) :=
  privateLeafVertexEquiv n t (Sum.inl vertex)

/-- A private leaf of a vertex. -/
def privateLeafTip {n t : ℕ} (vertex : Fin n) (leaf : Fin t) :
    Fin (n + n * t) :=
  privateLeafVertexEquiv n t (Sum.inr (vertex, leaf))

/-- The vertex equivalence sends an old vertex to the left summand. -/
@[simp] theorem privateLeafVertexEquiv_symm_old {n t : ℕ}
    (vertex : Fin n) :
    (privateLeafVertexEquiv n t).symm (privateLeafOldVertex vertex) =
      Sum.inl vertex := by
  simp [privateLeafOldVertex]

/-- The vertex equivalence sends a leaf tip to the right summand. -/
@[simp] theorem privateLeafVertexEquiv_symm_tip {n t : ℕ}
    (vertex : Fin n) (leaf : Fin t) :
    (privateLeafVertexEquiv n t).symm (privateLeafTip vertex leaf) =
      Sum.inr (vertex, leaf) := by
  simp [privateLeafTip]

/-- Each old edge persists, and every private leaf has one incidence
to its parent old vertex. -/
def privateLeafEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) (t : ℕ) :
    List (Fin (n + n * t) × Fin (n + n * t)) :=
  (edges.map fun edge =>
    (privateLeafOldVertex edge.1, privateLeafOldVertex edge.2)) ++
  List.ofFn (fun index : Fin (n * t) =>
    let pair := finProdFinEquiv.symm index
    (privateLeafOldVertex pair.1, privateLeafTip pair.1 pair.2))

/-- The checked public graph with `t` leaves at every old vertex. -/
def privateLeafGraphCode {n : ℕ}
    (edges : List (Fin n × Fin n)) (t : ℕ) : Code :=
  ofEdges (n + n * t) (privateLeafEdges edges t)

/-- The private leaf graph adds `t` leaf edges per vertex. -/
@[simp] theorem privateLeafEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (t : ℕ) :
    (privateLeafEdges edges t).length = edges.length + n * t := by
  simp [privateLeafEdges]

/-- Split a numeric assignment into its old-vertex and private-leaf
assignments. -/
def privateLeafAssignmentEquiv (n t : ℕ) :
    (Fin (n + n * t) → Fin 2) ≃
      (Fin n → Fin 2) × (Fin n × Fin t → Fin 2) :=
  (Equiv.arrowCongr (privateLeafVertexEquiv n t).symm
      (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n × Fin t) (Fin 2))

/-- The private leaf assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem privateLeafAssignmentEquiv_old {n t : ℕ}
    (assignment : Fin (n + n * t) → Fin 2)
    (vertex : Fin n) :
    (privateLeafAssignmentEquiv n t assignment).1 vertex =
      assignment (privateLeafOldVertex vertex) := by
  rfl

/-- The private leaf assignment equivalence reads leaf tips from the assignment. -/
@[simp] theorem privateLeafAssignmentEquiv_tip {n t : ℕ}
    (assignment : Fin (n + n * t) → Fin 2)
    (vertex : Fin n) (leaf : Fin t) :
    (privateLeafAssignmentEquiv n t assignment).2 (vertex, leaf) =
      assignment (privateLeafTip vertex leaf) := by
  rfl

/-- The edge weight of the private leaf graph splits into the old edge weight and the leaf edge
    factors. -/
theorem privateLeafEdgeWeight_eq {n t : ℕ}
    (edges : List (Fin n × Fin n))
    (assignment : Fin (n + n * t) → Fin 2) :
    edgeWeight independentSetNAND (privateLeafEdges edges t) assignment =
      edgeWeight independentSetNAND edges
        (privateLeafAssignmentEquiv n t assignment).1 *
      ∏ pair : Fin n × Fin t,
        independentSetNAND
          ((privateLeafAssignmentEquiv n t assignment).1 pair.1)
          ((privateLeafAssignmentEquiv n t assignment).2 pair) := by
  classical
  simp only [edgeWeight, privateLeafEdges, List.map_append,
    List.prod_append, List.map_map, List.map_ofFn, List.prod_ofFn]
  congr 1
  apply Fintype.prod_equiv finProdFinEquiv.symm
  intro index
  simp [privateLeafOldVertex, privateLeafTip]

/-- Number of old vertices absent from a selected independent set. -/
def privateLeafUnselectedCount {n : ℕ}
    (old : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun vertex : Fin n => old vertex ≠ 1).card

private theorem privateLeafNAND_sum (first : Fin 2) :
    (∑ second : Fin 2, independentSetNAND first second) =
      if first = 1 then 1 else 2 := by
  fin_cases first <;>
    simp [Fin.sum_univ_two, independentSetNAND]

private theorem privateLeafChoices_product {n t : ℕ}
    (old : Fin n → Fin 2) :
    (∏ pair : Fin n × Fin t,
      ∑ bit : Fin 2, independentSetNAND (old pair.1) bit) =
      (2 ^ t) ^ privateLeafUnselectedCount old := by
  classical
  simp only [privateLeafNAND_sum]
  rw [Fintype.prod_prod_type]
  have hvertex (vertex : Fin n) :
      (∏ _leaf : Fin t,
        if old vertex = 1 then (1 : ℕ) else 2) =
      if old vertex = 1 then 1 else 2 ^ t := by
    split_ifs <;> simp
  simp_rw [hvertex]
  simp [privateLeafUnselectedCount, Finset.prod_ite, Finset.prod_const]

/-- Once old vertices are fixed, each private leaf is free precisely
when its parent old vertex is absent. -/
theorem privateLeafFiber_sum {n t : ℕ}
    (old : Fin n → Fin 2) :
    (∑ leaves : Fin n × Fin t → Fin 2,
      ∏ pair : Fin n × Fin t,
        independentSetNAND (old pair.1) (leaves pair)) =
      (2 ^ t) ^ privateLeafUnselectedCount old := by
  classical
  rw [← Fintype.prod_sum]
  exact privateLeafChoices_product old

/-- The exact checked graph-matrix value after private-leaf
attachment. This includes empty graphs, loops, and repeated edges. -/
theorem privateLeafGraphCode_value {n t : ℕ}
    (edges : List (Fin n × Fin n)) :
    value independentSetNAND (privateLeafGraphCode edges t) =
      ∑ old : Fin n → Fin 2,
        edgeWeight independentSetNAND edges old *
          (2 ^ t) ^ privateLeafUnselectedCount old := by
  classical
  rw [privateLeafGraphCode, value_ofEdges_eq_list]
  calc
    (∑ assignment : Fin (n + n * t) → Fin 2,
        edgeWeight independentSetNAND (privateLeafEdges edges t)
          assignment) =
      ∑ pair : (Fin n → Fin 2) × (Fin n × Fin t → Fin 2),
        edgeWeight independentSetNAND edges pair.1 *
          (∏ index : Fin n × Fin t,
            independentSetNAND (pair.1 index.1) (pair.2 index)) := by
        apply Fintype.sum_equiv (privateLeafAssignmentEquiv n t)
        intro assignment
        exact privateLeafEdgeWeight_eq edges assignment
    _ = ∑ old : Fin n → Fin 2,
        ∑ leaves : Fin n × Fin t → Fin 2,
          edgeWeight independentSetNAND edges old *
            (∏ index : Fin n × Fin t,
              independentSetNAND (old index.1) (leaves index)) := by
        rw [Fintype.sum_prod_type]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro old _
        rw [← Finset.mul_sum]
        rw [privateLeafFiber_sum]

/-- The private-leaf polynomial of an arbitrary ordered graph. -/
noncomputable def privateLeafPolynomial {n : ℕ}
    (edges : List (Fin n × Fin n)) : Polynomial ℕ :=
  ∑ old : Fin n → Fin 2,
    Polynomial.C (edgeWeight independentSetNAND edges old) *
      Polynomial.X ^ privateLeafUnselectedCount old

/-- The private leaf polynomial at a point sums the old edge weight times the point raised to the
    unselected count. -/
theorem privateLeafPolynomial_eval {n : ℕ}
    (edges : List (Fin n × Fin n)) (point : ℕ) :
    (privateLeafPolynomial edges).eval point =
      ∑ old : Fin n → Fin 2,
        edgeWeight independentSetNAND edges old *
          point ^ privateLeafUnselectedCount old := by
  simp [privateLeafPolynomial, Polynomial.eval_finsetSum]

/-- Every private-leaf graph value is one evaluation of its fixed
source polynomial at a power of two. -/
theorem privateLeafGraphCode_value_eq_polynomial_eval {n t : ℕ}
    (edges : List (Fin n × Fin n)) :
    value independentSetNAND (privateLeafGraphCode edges t) =
      (privateLeafPolynomial edges).eval (2 ^ t) := by
  rw [privateLeafGraphCode_value, privateLeafPolynomial_eval]

/-- Each coefficient of the private leaf polynomial sums the old edge weights with the given
    unselected count. -/
theorem privateLeafPolynomial_coeff {n : ℕ}
    (edges : List (Fin n × Fin n)) (degree : ℕ) :
    (privateLeafPolynomial edges).coeff degree =
      ∑ old : Fin n → Fin 2,
        if privateLeafUnselectedCount old = degree then
          edgeWeight independentSetNAND edges old else 0 := by
  simp [privateLeafPolynomial, eq_comm]

/-- Selected old vertices of a two-state assignment. -/
def privateLeafSelected {n : ℕ}
    (old : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun vertex => old vertex = 1

/-- The selected and unselected counts add up to `n`. -/
theorem privateLeafSelected_card_add_unselected {n : ℕ}
    (old : Fin n → Fin 2) :
    (privateLeafSelected old).card +
      privateLeafUnselectedCount old = n := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)))
    (p := fun vertex => old vertex = 1)
  simpa [privateLeafSelected, privateLeafUnselectedCount] using h

/-- A two-state old-vertex assignment and its selected finite set are
equivalent; this also covers the empty vertex type. -/
noncomputable def privateLeafSelectionEquiv (n : ℕ) :
    (Fin n → Fin 2) ≃ Finset (Fin n) := by
  classical
  refine
    { toFun := privateLeafSelected
      invFun := fun selected vertex =>
        if vertex ∈ selected then 1 else 0
      left_inv := ?_
      right_inv := ?_ }
  · intro old
    funext vertex
    by_cases h : old vertex = 1
    · simp [privateLeafSelected, h]
    · have hzero : old vertex = 0 := by
        apply Fin.ext
        have hlt := (old vertex).isLt
        have hne : (old vertex).val ≠ 1 := by
          intro heq
          exact h (Fin.ext heq)
        omega
      simp [privateLeafSelected, hzero]
  · intro selected
    ext vertex
    simp [privateLeafSelected]

/-- An independent finite vertex set for an ordered graph edge list. -/
def GraphIndependent {n : ℕ}
    (edges : List (Fin n × Fin n))
    (selected : Finset (Fin n)) : Prop :=
  ∀ edge ∈ edges,
    ¬ (edge.1 ∈ selected ∧ edge.2 ∈ selected)

/-- The NAND edge weight is the indicator of independence. -/
theorem independentSetNAND_edgeWeight_eq_indicator {n : ℕ}
    (edges : List (Fin n × Fin n))
    (old : Fin n → Fin 2) :
    edgeWeight independentSetNAND edges old =
      if GraphIndependent edges (privateLeafSelected old) then
        1 else 0 := by
  induction edges with
  | nil => simp [edgeWeight, GraphIndependent]
  | cons edge rest ih =>
      have hcons :
          GraphIndependent (edge :: rest) (privateLeafSelected old) ↔
            ¬ (old edge.1 = 1 ∧ old edge.2 = 1) ∧
              GraphIndependent rest (privateLeafSelected old) := by
        simp [GraphIndependent, privateLeafSelected]
      by_cases hbad : old edge.1 = 1 ∧ old edge.2 = 1
      · simp [edgeWeight, independentSetNAND, hbad, hcons]
      · simpa [edgeWeight, independentSetNAND, hbad, hcons] using ih

/-- The natural NAND graph value literally counts independent finite
sets of the checked edge-list graph. -/
theorem independentSetNAND_value_eq_card {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    value independentSetNAND (ofEdges n edges) =
      Nat.card {selected : Finset (Fin n) //
        GraphIndependent edges selected} := by
  classical
  rw [value_ofEdges_eq_list, Nat.card_eq_fintype_card]
  calc
    (∑ old : Fin n → Fin 2,
      edgeWeight independentSetNAND edges old) =
        ∑ old : Fin n → Fin 2,
          if GraphIndependent edges (privateLeafSelected old) then
            1 else 0 := by
              apply Finset.sum_congr rfl
              intro old _
              exact independentSetNAND_edgeWeight_eq_indicator edges old
    _ = ∑ selected : Finset (Fin n),
          if GraphIndependent edges selected then 1 else 0 := by
            apply Fintype.sum_equiv (privateLeafSelectionEquiv n)
            intro old
            rfl
    _ = _ := by
      rw [Finset.sum_boole]
      rw [Fintype.card_subtype]
      simp

/-- The unselected count is `n` minus the selected count. -/
theorem privateLeafUnselectedCount_eq_sub_selected {n : ℕ}
    (old : Fin n → Fin 2) :
    privateLeafUnselectedCount old =
      n - (privateLeafSelected old).card := by
  have h := privateLeafSelected_card_add_unselected old
  omega

/-- Any coefficient counts the independent old-vertex sets having
the indicated number of unselected vertices. -/
theorem privateLeafPolynomial_coeff_eq_card {n : ℕ}
    (edges : List (Fin n × Fin n)) (degree : ℕ) :
    (privateLeafPolynomial edges).coeff degree =
      Nat.card {selected : Finset (Fin n) //
        n - selected.card = degree ∧ GraphIndependent edges selected} := by
  classical
  rw [privateLeafPolynomial_coeff, Nat.card_eq_fintype_card]
  calc
    (∑ old : Fin n → Fin 2,
      if privateLeafUnselectedCount old = degree then
        edgeWeight independentSetNAND edges old else 0) =
      ∑ old : Fin n → Fin 2,
        if n - (privateLeafSelected old).card = degree ∧
            GraphIndependent edges (privateLeafSelected old) then
          1 else 0 := by
            apply Finset.sum_congr rfl
            intro old _
            rw [privateLeafUnselectedCount_eq_sub_selected,
              independentSetNAND_edgeWeight_eq_indicator]
            by_cases hdegree :
                n - (privateLeafSelected old).card = degree <;>
              simp [hdegree]
    _ = ∑ selected : Finset (Fin n),
          if n - selected.card = degree ∧
              GraphIndependent edges selected then 1 else 0 := by
            apply Fintype.sum_equiv (privateLeafSelectionEquiv n)
            intro old
            rfl
    _ = _ := by
      rw [Finset.sum_boole, Fintype.card_subtype]
      simp

/-- The indicated coefficient of the private-leaf polynomial on the
concrete one-hot graph is exactly the proper three-colouring count. -/
theorem threeChoicePrivateLeafPolynomial_coeff {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (privateLeafPolynomial (threeChoiceNumericEdges edges)).coeff
        (n * 2) =
      Nat.card {colour : Fin n → Fin 3 //
        ProperThreeColouring edges colour} := by
  rw [privateLeafPolynomial_coeff_eq_card]
  have hpredicate (selected : Finset (Fin (n * 3))) :
      (n * 3 - selected.card = n * 2 ∧
        GraphIndependent (threeChoiceNumericEdges edges) selected) ↔
      (selected.card = n ∧
        ThreeChoiceNumericIndependent edges selected) := by
    have hbound : selected.card ≤ n * 3 := by
      simpa using Finset.card_le_univ selected
    constructor
    · rintro ⟨hdegree, hind⟩
      constructor
      · omega
      · exact hind
    · rintro ⟨hcard, hind⟩
      constructor
      · omega
      · exact hind
  exact (Nat.card_congr (Equiv.subtypeEquivRight hpredicate)).trans
    (properThreeColouring_card_eq_numericChoice_card edges).symm

end SymPlGH.Problem.GraphMatrix
