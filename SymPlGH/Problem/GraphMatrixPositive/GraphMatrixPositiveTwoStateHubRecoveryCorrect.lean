module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubSemantics
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafEquation
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoStageCoefficientGridCorrect
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateChartRatios
public import Mathlib.Tactic

/-!
# Exact coefficient recovery from the equal-diagonal hub grid

The checked hub answers are divided by their known nonzero scalar.
The resulting rectangular grid has degree/selected-edge coefficients
`twoStateFiberCount`; two exact interpolation passes recover its
selected-edge-zero column and therefore the ordinary independent-set
value.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The fixed rational ratio on one selected endpoint. -/
abbrev equalDiagonalTheta (a b : ℕ) : ℚ :=
  positiveTwoStateTheta a b

/-- The fixed rational selected-edge ratio. -/
abbrev equalDiagonalSelectedRatio (a b : ℕ) : ℚ :=
  positiveTwoStateEdgeRatio a b a

/-- The known positive factor in one checked hub answer. -/
def equalDiagonalHubScale (a : ℕ) (m k t : ℕ) : ℚ :=
  (2 : ℚ) * (a : ℚ) ^ (k * m + 2 * m * t)

/-- Divide the official natural hub answer by its known scalar. -/
def equalDiagonalHubNormalizedAnswer
    (a b : ℕ) (source : Code) (k t : ℕ) : ℚ :=
  ((value (positiveTwoStateMatrix a b a)
      (twoStateHubCode source k t) : ℕ) : ℚ) /
    equalDiagonalHubScale a (edgesOfCode source).length k t

/-- The bounded two-statistic sum appearing in the normalized answer. -/
def equalDiagonalHubFiberSum {n : ℕ}
    (a b : ℕ) (edges : List (Fin n × Fin n))
    (k t : ℕ) : ℚ :=
  ∑ degree ∈ Finset.range (2 * edges.length + 1),
    ∑ selected ∈ Finset.range (edges.length + 1),
      (twoStateFiberCount edges degree selected : ℚ) *
        (equalDiagonalTheta a b) ^
          (k * degree + t * degree) *
        (equalDiagonalSelectedRatio a b) ^ (k * selected)

/-- Normalization of the official natural answer leaves exactly the
bounded `(D,H)` fiber sum. -/
theorem equalDiagonalHubNormalizedAnswer_eq_fiberSum
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (source : Code) (k t : ℕ) :
    equalDiagonalHubNormalizedAnswer a b source k t =
      equalDiagonalHubFiberSum a b (edgesOfCode source) k t := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hscale : equalDiagonalHubScale a
      (edgesOfCode source).length k t ≠ 0 := by
    unfold equalDiagonalHubScale
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha0)
  unfold equalDiagonalHubNormalizedAnswer
  rw [positiveTwoState_value_natCast]
  rw [positiveTwoState_equalDiagonal_hubCode_value a b ha hb]
  change
    (equalDiagonalHubScale a (edgesOfCode source).length k t *
      equalDiagonalHubFiberSum a b (edgesOfCode source) k t) /
        equalDiagonalHubScale a (edgesOfCode source).length k t = _
  field_simp [hscale]

/-- The normalized official sample is the inner and outer polynomial
evaluation expected by the two-stage coefficient machine. -/
theorem equalDiagonalHubNormalizedAnswer_eq_twoStageSum
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (source : Code) (k t : ℕ) :
    equalDiagonalHubNormalizedAnswer a b source k t =
      ∑ degree : Fin (2 * (edgesOfCode source).length + 1),
        (equalDiagonalTheta a b) ^ (k * degree.val) *
          (∑ selected : Fin ((edgesOfCode source).length + 1),
            (twoStateFiberCount (edgesOfCode source)
                degree.val selected.val : ℚ) *
              ((equalDiagonalSelectedRatio a b) ^ k) ^ selected.val) *
          ((equalDiagonalTheta a b) ^ t) ^ degree.val := by
  rw [equalDiagonalHubNormalizedAnswer_eq_fiberSum a b ha hb]
  unfold equalDiagonalHubFiberSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro degree _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro selected _
  have ht : (equalDiagonalTheta a b) ^ (t * degree.val) =
      ((equalDiagonalTheta a b) ^ t) ^ degree.val := by
    rw [pow_mul]
  have hy : (equalDiagonalSelectedRatio a b) ^ (k * selected.val) =
      ((equalDiagonalSelectedRatio a b) ^ k) ^ selected.val := by
    rw [pow_mul]
  rw [pow_add, ht, hy]
  ring

/-- There is one left node more than the number of edges. -/
@[simp] theorem equalDiagonalHubLeftNodes_length
    (a b : ℕ) (source : Code) :
    ((positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source).1.length =
        (edgesOfCode source).length + 1 := by
  simp [positiveTwoStateNodeRowsProgram_run]

/-- There are `2 * edges + 1` right nodes. -/
@[simp] theorem equalDiagonalHubRightNodes_length
    (a b : ℕ) (source : Code) :
    ((positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source).2.length =
        2 * (edgesOfCode source).length + 1 := by
  simp [positiveTwoStateNodeRowsProgram_run]

/-- The left nodes are the successive powers of the selected ratio. -/
theorem equalDiagonalHubLeftNodes_get
    (a b : ℕ) (source : Code)
    (index : Fin ((positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source).1.length) :
    ((positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source).1.get index =
        (equalDiagonalSelectedRatio a b) ^ index.val := by
  simp [positiveTwoStateNodeRowsProgram_run]

/-- The right nodes are the successive powers of `equalDiagonalTheta a b`. -/
theorem equalDiagonalHubRightNodes_get
    (a b : ℕ) (source : Code)
    (index : Fin ((positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source).2.length) :
    ((positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source).2.get index =
        (equalDiagonalTheta a b) ^ index.val := by
  simp [positiveTwoStateNodeRowsProgram_run]

private theorem sum_fin_of_equal_length
    {left right : ℕ} (hlength : left = right)
    (f : ℕ → ℚ) :
    (∑ index : Fin left, f index.val) =
      ∑ index : Fin right, f index.val := by
  subst right
  rfl

private theorem sum_fin_grid_of_equal_lengths
    {left left' right right' : ℕ}
    (hleft : left = left') (hright : right = right')
    (f : ℕ → ℕ → ℚ) :
    (∑ degree : Fin right,
      ∑ selected : Fin left, f degree.val selected.val) =
    ∑ degree : Fin right',
      ∑ selected : Fin left', f degree.val selected.val := by
  subst left'
  subst right'
  rfl

/-- Exact recovery on the complete official hub-answer grid. The
node rows are the source-paid physical rows, and the only matrix
hypotheses are positive entries and nonzero determinant. -/
theorem equalDiagonalHubRecovery_correct
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hrank : a ^ 2 ≠ b ^ 2) (source : Code) :
    let nodes := (positiveTwoStateNodeRowsProgram
      (equalDiagonalTheta a b)
      (equalDiagonalSelectedRatio a b)).run source
    (twoStageCoefficientGridProgram (equalDiagonalTheta a b)).run
      (nodes.1, nodes.2,
        List.ofFn fun k : Fin nodes.1.length =>
          List.ofFn fun t : Fin nodes.2.length =>
            equalDiagonalHubNormalizedAnswer a b source
              k.val t.val) =
      ((value independentSetNAND source : ℕ) : ℚ) := by
  dsimp only
  let nodes := (positiveTwoStateNodeRowsProgram
    (equalDiagonalTheta a b)
    (equalDiagonalSelectedRatio a b)).run source
  let leftNodes := nodes.1
  let rightNodes := nodes.2
  have hleftLength : leftNodes.length =
      (edgesOfCode source).length + 1 := by
    exact equalDiagonalHubLeftNodes_length a b source
  have hrightLength : rightNodes.length =
      2 * (edgesOfCode source).length + 1 := by
    exact equalDiagonalHubRightNodes_length a b source
  have hrows := positive_two_state_equal_node_rows
    a b ha hb hrank source
  have hnodupLeft : leftNodes.Nodup := hrows.1
  have hnodupRight : rightNodes.Nodup := hrows.2.1
  have htheta : equalDiagonalTheta a b ≠ 0 :=
    ne_of_gt (positive_two_state_equal_ratios a b ha hb hrank).1
  have hpositive : 0 < leftNodes.length := by
    rw [hleftLength]
    omega
  have hgetLeft (k : Fin leftNodes.length) :
      leftNodes.get k =
        (equalDiagonalSelectedRatio a b) ^ k.val :=
    equalDiagonalHubLeftNodes_get a b source k
  have hgetRight (t : Fin rightNodes.length) :
      rightNodes.get t =
        (equalDiagonalTheta a b) ^ t.val :=
    equalDiagonalHubRightNodes_get a b source t
  let coefficients : Fin rightNodes.length →
      Fin leftNodes.length → ℚ :=
    fun degree selected =>
      (twoStateFiberCount (edgesOfCode source)
        degree.val selected.val : ℚ)
  have hgrid :
      (List.ofFn fun k : Fin leftNodes.length =>
        List.ofFn fun t : Fin rightNodes.length =>
          equalDiagonalHubNormalizedAnswer a b source
            k.val t.val) =
      (List.ofFn fun k : Fin leftNodes.length =>
        List.ofFn fun t : Fin rightNodes.length =>
          ∑ degree : Fin rightNodes.length,
            (equalDiagonalTheta a b) ^ (k.val * degree.val) *
              (∑ selected : Fin leftNodes.length,
                coefficients degree selected *
                  (leftNodes.get k) ^ selected.val) *
              (rightNodes.get t) ^ degree.val) := by
    apply List.ofFn_inj.mpr
    funext k
    apply List.ofFn_inj.mpr
    funext t
    have hsample := equalDiagonalHubNormalizedAnswer_eq_twoStageSum
      a b ha hb source k.val t.val
    simp only [hgetLeft k, hgetRight t]
    rw [hsample]
    let f : ℕ → ℕ → ℚ := fun degree selected =>
      (equalDiagonalTheta a b) ^ (k.val * degree) *
        ((twoStateFiberCount (edgesOfCode source)
          degree selected : ℕ) : ℚ) *
        ((equalDiagonalSelectedRatio a b) ^ k.val) ^ selected *
        ((equalDiagonalTheta a b) ^ t.val) ^ degree
    have htransport := (sum_fin_grid_of_equal_lengths
      hleftLength hrightLength f).symm
    simpa only [Finset.mul_sum, Finset.sum_mul,
      coefficients, f, mul_assoc] using htransport
  have hrecover := twoStageCoefficientGridProgram_correct
    (equalDiagonalTheta a b) htheta leftNodes rightNodes
    hnodupLeft hnodupRight hpositive coefficients
  have hcount :
      (∑ degree : Fin rightNodes.length,
        coefficients degree ⟨0, hpositive⟩) =
        ((value independentSetNAND source : ℕ) : ℚ) := by
    change (∑ degree : Fin rightNodes.length,
      (twoStateFiberCount (edgesOfCode source) degree.val 0 : ℚ)) = _
    rw [sum_fin_of_equal_length hrightLength
      (fun degree =>
        (twoStateFiberCount (edgesOfCode source) degree 0 : ℚ))]
    have hfin :
        (∑ degree : Fin (2 * (edgesOfCode source).length + 1),
          (twoStateFiberCount (edgesOfCode source) degree.val 0 : ℚ)) =
        ∑ degree ∈ Finset.range (2 * (edgesOfCode source).length + 1),
          (twoStateFiberCount (edgesOfCode source) degree 0 : ℚ) := by
      exact Fin.sum_univ_eq_sum_range
        (fun degree =>
          (twoStateFiberCount (edgesOfCode source) degree 0 : ℚ))
        (2 * (edgesOfCode source).length + 1)
    rw [hfin]
    have h := twoStateFiberCount_zero_sum_eq_independentSet
      (edgesOfCode source)
    rw [ofEdges_edgesOfCode source] at h
    exact_mod_cast h
  change (twoStageCoefficientGridProgram
    (equalDiagonalTheta a b)).run
      (leftNodes, rightNodes,
        List.ofFn fun k : Fin leftNodes.length =>
          List.ofFn fun t : Fin rightNodes.length =>
            equalDiagonalHubNormalizedAnswer a b source
              k.val t.val) = _
  rw [hgrid, hrecover]
  exact hcount

end SymPlGH.Problem.GraphMatrix
