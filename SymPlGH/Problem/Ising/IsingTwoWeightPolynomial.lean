module

public import SymPlGH.Problem.Ising.IsingSpinInsertionIdentity

/-!
# Two edge weights for planar Ising sums

An occurrence mask partitions the edges into two classes. The resulting
Ising value is a polynomial of degree at most the edge count in either
weight while the other weight is fixed. Sign-flipped edges are the
specialization at the pair `(ρ, -ρ)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators

/-- Number of disagreeing occurrences in one class of a Boolean edge
mask. Parallel edges are counted separately, while loops never count. -/
def isingClassDisagreementCount
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (assignment : Fin input.val.vertices → Fin 2)
    (edgeClass : Bool) : ℕ :=
  let graph := input.val.toGraph (Classical.choose input.property)
  ∑ edge : Fin input.val.edges.length,
    if selected edge = edgeClass ∧
        assignment (graph.src edge) ≠ assignment (graph.dst edge)
    then 1 else 0

/-- The number of disagreeing edges of a class is at most the number of edges. -/
theorem isingClassDisagreementCount_le_edges
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool)
    (assignment : Fin input.val.vertices → Fin 2)
    (edgeClass : Bool) :
    isingClassDisagreementCount input selected assignment edgeClass ≤
      input.val.edges.length := by
  unfold isingClassDisagreementCount
  calc
    (∑ edge : Fin input.val.edges.length,
      if selected edge = edgeClass ∧
          assignment
              ((input.val.toGraph (Classical.choose input.property)).src edge) ≠
            assignment
              ((input.val.toGraph (Classical.choose input.property)).dst edge)
      then 1 else 0) ≤
        ∑ _edge : Fin input.val.edges.length, 1 := by
          apply Finset.sum_le_sum
          intro edge _
          split_ifs <;> omega
    _ = input.val.edges.length := by simp

/-- The assignment sum with one off-diagonal edge weight for each
class of the mask. -/
def twoWeightIsingValue
    (field : ExactFieldPresentation)
    (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) : field.K := by
  classical
  let graph := input.val.toGraph (Classical.choose input.property)
  exact ∑ assignment : Fin input.val.vertices → Fin 2,
    ∏ edge : Fin input.val.edges.length,
      if assignment (graph.src edge) = assignment (graph.dst edge)
      then 1 else if selected edge then second else first

/-- The two-weight Ising value sums, over assignments, the two weights raised to the disagreement
    counts of the two edge classes. -/
theorem twoWeightIsingValue_eq_disagreementPowers
    (field : ExactFieldPresentation)
    (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    twoWeightIsingValue field first second input selected =
      ∑ assignment : Fin input.val.vertices → Fin 2,
        first ^ isingClassDisagreementCount input selected assignment false *
          second ^ isingClassDisagreementCount input selected assignment true := by
  classical
  unfold twoWeightIsingValue
  apply Finset.sum_congr rfl
  intro assignment _
  let graph := input.val.toGraph (Classical.choose input.property)
  change (∏ edge : Fin input.val.edges.length,
      if assignment (graph.src edge) = assignment (graph.dst edge)
      then (1 : field.K) else if selected edge then second else first) = _
  rw [isingClassDisagreementCount, isingClassDisagreementCount,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro edge _
  cases hselected : selected edge <;>
    by_cases heq : assignment (graph.src edge) =
      assignment (graph.dst edge) <;>
    simp [graph, hselected, heq]

/-- The signed-edge Ising sum is the two-weight specialization. -/
theorem signedEdgeIsingValue_eq_twoWeight
    (field : ExactFieldPresentation) (weight : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    signedEdgeIsingValue field weight input selected =
      twoWeightIsingValue field weight (-weight) input selected := by
  rfl

/-- Polynomial in the first edge-class weight, with the second fixed. -/
def twoWeightFirstPolynomial
    (field : ExactFieldPresentation) (second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    Polynomial field.K :=
  ∑ assignment : Fin input.val.vertices → Fin 2,
    Polynomial.C
        (second ^ isingClassDisagreementCount input selected assignment true) *
      Polynomial.X ^
        isingClassDisagreementCount input selected assignment false

/-- Polynomial in the second edge-class weight, with the first fixed. -/
def twoWeightSecondPolynomial
    (field : ExactFieldPresentation) (first : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    Polynomial field.K :=
  ∑ assignment : Fin input.val.vertices → Fin 2,
    Polynomial.C
        (first ^ isingClassDisagreementCount input selected assignment false) *
      Polynomial.X ^
        isingClassDisagreementCount input selected assignment true

/-- The first two-weight polynomial evaluated at `first` is the two-weight Ising value at `first`
    and `second`. -/
theorem twoWeightFirstPolynomial_eval
    (field : ExactFieldPresentation) (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (twoWeightFirstPolynomial field second input selected).eval first =
      twoWeightIsingValue field first second input selected := by
  rw [twoWeightIsingValue_eq_disagreementPowers]
  simp only [twoWeightFirstPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  apply Finset.sum_congr rfl
  intro assignment _
  ring

/-- The second two-weight polynomial evaluated at `second` is the two-weight Ising value at `first`
    and `second`. -/
theorem twoWeightSecondPolynomial_eval
    (field : ExactFieldPresentation) (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (twoWeightSecondPolynomial field first input selected).eval second =
      twoWeightIsingValue field first second input selected := by
  rw [twoWeightIsingValue_eq_disagreementPowers]
  simp only [twoWeightSecondPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- The first two-weight polynomial has degree at most the number of edges. -/
theorem twoWeightFirstPolynomial_degree_lt
    (field : ExactFieldPresentation) (second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (twoWeightFirstPolynomial field second input selected).degree <
      input.val.edges.length + 1 := by
  have hdegree :
      (twoWeightFirstPolynomial field second input selected).degree ≤
        (input.val.edges.length : WithBot ℕ) := by
    unfold twoWeightFirstPolynomial
    refine (Polynomial.degree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro assignment _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
      (WithBot.coe_le_coe.mpr
        (isingClassDisagreementCount_le_edges input selected assignment false))
  exact hdegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))

/-- The second two-weight polynomial has degree at most the number of edges. -/
theorem twoWeightSecondPolynomial_degree_lt
    (field : ExactFieldPresentation) (first : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    (twoWeightSecondPolynomial field first input selected).degree <
      input.val.edges.length + 1 := by
  have hdegree :
      (twoWeightSecondPolynomial field first input selected).degree ≤
        (input.val.edges.length : WithBot ℕ) := by
    unfold twoWeightSecondPolynomial
    refine (Polynomial.degree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro assignment _
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans
      (WithBot.coe_le_coe.mpr
        (isingClassDisagreementCount_le_edges input selected assignment true))
  exact hdegree.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))

end SymPlGH.GHStatement
