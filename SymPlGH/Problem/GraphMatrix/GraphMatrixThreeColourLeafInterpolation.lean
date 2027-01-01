module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourChoiceValue
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetPowerTwoNodesProgram
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Rational interpolation of private-leaf independent-set queries

For a checked source with `n` vertices, the one-hot graph has `3n`
vertices. Attaching `t` private leaves per one-hot vertex evaluates a
fixed degree-at-most-`3n` polynomial at `2^t`. Its `2n` coefficient is
the source's rational three-colouring value.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The private leaf polynomial has degree at most `n`. -/
theorem privateLeafPolynomial_natDegree_le {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (privateLeafPolynomial edges).natDegree ≤ n := by
  classical
  unfold privateLeafPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro old _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (by simpa [privateLeafUnselectedCount] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin n))
        (fun vertex => old vertex ≠ 1)))

/-- The one-hot leaf polynomial over the exact rational presentation. -/
noncomputable def threeChoiceLeafRationalPolynomial
    (source : Code) : Polynomial ℚ :=
  (privateLeafPolynomial
    (threeChoiceNumericEdges (edgesOfCode source))).map
      (Nat.castRingHom ℚ)

/-- The three-choice leaf polynomial has degree less than three times the number of vertices plus
    one. -/
theorem threeChoiceLeafRationalPolynomial_degree_lt
    (source : Code) :
    (threeChoiceLeafRationalPolynomial source).degree <
      source.val.variableCount * 3 + 1 := by
  have hnat :
      (threeChoiceLeafRationalPolynomial source).natDegree ≤
        source.val.variableCount * 3 :=
    Polynomial.natDegree_map_le.trans
      (privateLeafPolynomial_natDegree_le
        (threeChoiceNumericEdges (edgesOfCode source)))
  exact Polynomial.degree_le_natDegree |>.trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hnat))

/-- The source-only interpolation node at index `t`. -/
def threeChoiceLeafNode (source : Code)
    (index : Fin (source.val.variableCount * 3 + 1)) : ℚ :=
  (2 : ℚ) ^ index.val

/-- The leaf nodes are distinct. -/
theorem threeChoiceLeafNode_injective (source : Code) :
    Function.Injective (threeChoiceLeafNode source) := by
  intro first second heq
  exact Fin.ext ((pow_right_injective₀
    (by norm_num : (0 : ℚ) < 2)
    (by norm_num : (2 : ℚ) ≠ 1)) heq)

/-- The interpolation nodes of the private-leaf queries. -/
def threeChoiceLeafNodes (source : Code) : List ℚ :=
  List.ofFn (threeChoiceLeafNode source)

/-- There are `3` three-choice leaf nodes per source variable, plus one. -/
@[simp] theorem threeChoiceLeafNodes_length (source : Code) :
    (threeChoiceLeafNodes source).length =
      source.val.variableCount * 3 + 1 := by
  simp [threeChoiceLeafNodes]

/-- The three-choice leaf nodes are distinct. -/
theorem threeChoiceLeafNodes_nodup (source : Code) :
    (threeChoiceLeafNodes source).Nodup := by
  apply List.nodup_ofFn.mpr
  exact threeChoiceLeafNode_injective source

/-- The actual natural NAND answer, cast into `ℚ`, is the exact
rational polynomial sample at the source-indexed node. -/
theorem threeChoiceLeafQuery_rationalSample
    (source : Code)
    (index : Fin (source.val.variableCount * 3 + 1)) :
    ((value independentSetNAND
      (privateLeafGraphCode
        (threeChoiceNumericEdges (edgesOfCode source))
        index.val) : ℕ) : ℚ) =
      (threeChoiceLeafRationalPolynomial source).eval
        (threeChoiceLeafNode source index) := by
  rw [privateLeafGraphCode_value_eq_polynomial_eval]
  change (((privateLeafPolynomial
      (threeChoiceNumericEdges (edgesOfCode source))).eval
      ((2 : ℕ) ^ index.val) : ℕ) : ℚ) =
    ((privateLeafPolynomial
      (threeChoiceNumericEdges (edgesOfCode source))).map
      (Nat.castRingHom ℚ)).eval ((2 : ℚ) ^ index.val)
  simpa [Nat.cast_pow] using
    (Polynomial.eval_map_apply
      (p := privateLeafPolynomial
        (threeChoiceNumericEdges (edgesOfCode source)))
      (Nat.castRingHom ℚ) (2 ^ index.val)).symm

/-- The coefficient of the three-choice leaf polynomial at twice the number of variables is the
    three-colouring value of the source. -/
theorem threeChoiceLeafRationalPolynomial_coeff
    (source : Code) :
    (threeChoiceLeafRationalPolynomial source).coeff
      (source.val.variableCount * 2) =
      value threeColouringMatrix source := by
  rw [threeChoiceLeafRationalPolynomial,
    Polynomial.coeff_map]
  exact threeChoicePrivateLeafPolynomial_coeff_eq_checkedValue source

end SymPlGH.Problem.GraphMatrix
