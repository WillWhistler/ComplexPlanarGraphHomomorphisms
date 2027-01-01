module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafEquation
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoStageCoefficientGridCorrect
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateNodeRows
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateChartRatios
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISFiniteQuery
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateGridNormalizationProgram
public import Mathlib.Tactic

/-!
# Exact recovery from degree-weighted leaf samples

For a positive unequal-diagonal rank-two two-state matrix, the
degree-weighted leaf graph gives the bivariate fiber polynomial after
division by a nonzero fixed baseline. The bounded fiber table is the
coefficient table consumed by the costed two-stage interpolation
machine.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The assignment-independent factor in one degree-leaf query. -/
def positiveTwoStateLeafBaseline
    (a b : ℕ) (source : Code) (k t : ℕ) : ℚ :=
  (a : ℚ) ^ (k * (edgesOfCode source).length) *
    (((a + b : ℕ) : ℚ) ^
      (2 * (edgesOfCode source).length * t))

/-- The leaf baseline is nonzero. -/
theorem positiveTwoStateLeafBaseline_ne_zero
    (a b : ℕ) (ha : 0 < a) (source : Code) (k t : ℕ) :
    positiveTwoStateLeafBaseline a b source k t ≠ 0 := by
  unfold positiveTwoStateLeafBaseline
  have hab : 0 < a + b := by omega
  positivity

/-- A natural oracle answer cast to rationals and divided by its
known baseline. -/
noncomputable def positiveTwoStateLeafNormalizedSample
    (a b c : ℕ) (source : Code) (k t : ℕ) : ℚ :=
  ((value (positiveTwoStateMatrix a b c)
      (twoStateDegreeLeafCode source k t) : ℕ) : ℚ) /
    positiveTwoStateLeafBaseline a b source k t

/-- Each physical normalized sample equals the exact fiber sum. -/
theorem positiveTwoStateLeafNormalizedSample_eq_fiberSum
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    (source : Code) (k t : ℕ) :
    positiveTwoStateLeafNormalizedSample a b c source k t =
      positiveTwoStateDegreeLeafFiberSum a b c
        (edgesOfCode source) k t := by
  have hbase := positiveTwoStateLeafBaseline_ne_zero
    a b ha source k t
  rw [positiveTwoStateLeafNormalizedSample,
    positiveTwoState_value_natCast,
    positiveTwoStateDegreeLeafCode_value a b c ha hb]
  change positiveTwoStateLeafBaseline a b source k t *
      positiveTwoStateDegreeLeafFiberSum a b c
        (edgesOfCode source) k t /
        positiveTwoStateLeafBaseline a b source k t = _
  exact mul_div_cancel_left₀ _ hbase

/-- The fiber expression in exactly the coefficient order used by
the two-stage physical interpolation machine. -/
theorem positiveTwoStateLeafFiberSum_eq_coefficientGrid
    (a b c : ℕ) {n : ℕ}
    (edges : List (Fin n × Fin n)) (k t : ℕ) :
    positiveTwoStateDegreeLeafFiberSum a b c edges k t =
      ∑ degree : Fin (2 * edges.length + 1),
        (((b : ℚ) / (a : ℚ)) ^ (k * degree.val)) *
          (∑ selected : Fin (edges.length + 1),
            (twoStateFiberCount edges degree.val selected.val : ℚ) *
              ((((a : ℚ) * (c : ℚ)) /
                ((b : ℚ) ^ 2)) ^ k) ^ selected.val) *
          (((((b + c : ℕ) : ℚ) /
            ((a + b : ℕ) : ℚ)) ^ t) ^ degree.val) := by
  unfold positiveTwoStateDegreeLeafFiberSum
  simp only [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro degree hdegree
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro selected hselected
  simp only [pow_mul]
  ring

/-- All exact normalized leaf samples on the source-derived power
grid recover the ordinary independent-set count. -/
theorem positiveTwoStateLeafNormalizedGrid_recover
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiag : a ≠ c) (hrank : a * c ≠ b * b)
    (source : Code) :
    let m := (edgesOfCode source).length
    let theta := positiveTwoStateTheta a b
    let x := positiveTwoStateLeafRatio a b c
    let y := positiveTwoStateEdgeRatio a b c
    let outer : List ℚ :=
      List.ofFn fun k : Fin (m + 1) => y ^ k.val
    let inner : List ℚ :=
      List.ofFn fun t : Fin (2 * m + 1) => x ^ t.val
    (twoStageCoefficientGridProgram theta).run
      (outer, inner,
        List.ofFn fun k : Fin outer.length =>
          List.ofFn fun t : Fin inner.length =>
            positiveTwoStateLeafNormalizedSample
              a b c source k.val t.val) =
      (ordinaryIS source : ℚ) := by
  intro m theta x y outer inner
  obtain ⟨_, htheta, hxpos, hxne, hypos, hyne⟩ :=
    positive_two_state_unequal_ratios a b c ha hb hc hdiag hrank
  have houter : outer.Nodup := by
    dsimp [outer]
    apply List.nodup_ofFn_ofInjective
    intro k l heq
    exact Fin.ext ((pow_right_injective₀ hypos hyne) heq)
  have hinner : inner.Nodup := by
    dsimp [inner]
    apply List.nodup_ofFn_ofInjective
    intro k l heq
    exact Fin.ext ((pow_right_injective₀ hxpos hxne) heq)
  have houterPositive : 0 < outer.length := by
    simp [outer]
  have houterLength : outer.length = m + 1 := by
    simp [outer]
  have hinnerLength : inner.length = 2 * m + 1 := by
    simp [inner]
  let degreeEquiv : Fin inner.length ≃ Fin (2 * m + 1) :=
    finCongr hinnerLength
  let selectedEquiv : Fin outer.length ≃ Fin (m + 1) :=
    finCongr houterLength
  let coefficients : Fin inner.length → Fin outer.length → ℚ :=
    fun degree selected =>
      (twoStateFiberCount (edgesOfCode source)
        degree.val selected.val : ℚ)
  have hgrid :
      (List.ofFn fun k : Fin outer.length =>
        List.ofFn fun t : Fin inner.length =>
          positiveTwoStateLeafNormalizedSample
            a b c source k.val t.val) =
      (List.ofFn fun k : Fin outer.length =>
        List.ofFn fun t : Fin inner.length =>
          ∑ degree : Fin inner.length,
            theta ^ (k.val * degree.val) *
              (∑ selected : Fin outer.length,
                coefficients degree selected *
                  (y ^ k.val) ^ selected.val) *
              (x ^ t.val) ^ degree.val) := by
    apply List.ofFn_inj.mpr
    funext k
    apply List.ofFn_inj.mpr
    funext t
    rw [positiveTwoStateLeafNormalizedSample_eq_fiberSum
      a b c ha hb source k.val t.val,
      positiveTwoStateLeafFiberSum_eq_coefficientGrid]
    symm
    apply Fintype.sum_equiv degreeEquiv
    intro degree
    simp only [coefficients, theta, x, y,
      positiveTwoStateTheta,
      positiveTwoStateLeafRatio,
      positiveTwoStateEdgeRatio]
    apply congrArg (fun z : ℚ =>
      ((b : ℚ) / (a : ℚ)) ^ (k.val * degree.val) *
        z *
        (((((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) ^
          t.val) ^ degree.val))
    apply Fintype.sum_equiv selectedEquiv
    intro selected
    simp [coefficients, degreeEquiv, selectedEquiv,
      finCongr]
  have houterNode : ∀ k : Fin outer.length,
      outer.get k = y ^ k.val := by
    intro k
    rw [List.get_eq_getElem]
    simp only [outer, List.getElem_ofFn]
  have hinnerNode : ∀ t : Fin inner.length,
      inner.get t = x ^ t.val := by
    intro t
    rw [List.get_eq_getElem]
    simp only [inner, List.getElem_ofFn]
  have hrecover := twoStageCoefficientGridProgram_powerNodes_correct
    theta x y htheta outer inner houter hinner houterPositive
      houterNode hinnerNode coefficients
  rw [← hgrid] at hrecover
  rw [hrecover]
  have hzero := twoStateFiberCount_zero_sum_eq_independentSet
    (edgesOfCode source)
  rw [ofEdges_edgesOfCode] at hzero
  have hcast := congrArg (fun count : ℕ => (count : ℚ)) hzero
  have hfin :
      (∑ degree : Fin inner.length,
        (twoStateFiberCount (edgesOfCode source)
          degree.val 0 : ℚ)) =
        (∑ degree : Fin (2 * m + 1),
          (twoStateFiberCount (edgesOfCode source)
            degree.val 0 : ℚ)) := by
    apply Fintype.sum_equiv degreeEquiv
    intro degree
    simp [degreeEquiv, finCongr]
  rw [show (∑ degree : Fin inner.length,
        coefficients degree ⟨0, houterPositive⟩) =
      (∑ degree : Fin inner.length,
        (twoStateFiberCount (edgesOfCode source)
          degree.val 0 : ℚ)) from rfl, hfin]
  simpa only [ordinaryIS, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range] using hcast

/-- The same recovery theorem for the node lists printed by the
source-paid standard-TM2 node-row program. -/
theorem positiveTwoStateLeafPrintedNodeGrid_recover
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hdiag : a ≠ c) (hrank : a * c ≠ b * b)
    (source : Code) :
    let theta := positiveTwoStateTheta a b
    let rows := (positiveTwoStateNodeRowsProgram
      (positiveTwoStateLeafRatio a b c)
      (positiveTwoStateEdgeRatio a b c)).run source
    (twoStageCoefficientGridProgram theta).run
      (rows.1, rows.2,
        List.ofFn fun k : Fin rows.1.length =>
          List.ofFn fun t : Fin rows.2.length =>
            positiveTwoStateLeafNormalizedSample
              a b c source k.val t.val) =
      (ordinaryIS source : ℚ) := by
  intro theta rows
  have h := positiveTwoStateLeafNormalizedGrid_recover
    a b c ha hb hc hdiag hrank source
  dsimp only [theta, rows]
  rw [positiveTwoStateNodeRowsProgram_eq_ofFn]
  exact h

/-- Applying the physical natural-answer normalizer to the exact
rectangular leaf oracle grid prints the semantic sample grid. -/
theorem positiveTwoStateLeafGridNormalization_oracle
    (a b c : ℕ) (source : Code) :
    (positiveTwoStateNaturalGridNormalizationProgram
      a b c false).run
        (source,
          List.ofFn fun k : Fin ((edgesOfCode source).length + 1) =>
            List.ofFn fun t : Fin
                (2 * (edgesOfCode source).length + 1) =>
              value (positiveTwoStateMatrix a b c)
                (twoStateDegreeLeafCode source k.val t.val)) =
      List.ofFn fun k : Fin ((edgesOfCode source).length + 1) =>
        List.ofFn fun t : Fin
            (2 * (edgesOfCode source).length + 1) =>
          positiveTwoStateLeafNormalizedSample
            a b c source k.val t.val := by
  simp only [positiveTwoStateNaturalGridNormalizationProgram_unequal_run,
    List.mapIdx_eq_ofFn, List.length_ofFn, List.get_ofFn,
    positiveTwoStateLeafNormalizedSample,
    positiveTwoStateLeafBaseline]
  apply List.ofFn_inj.mpr
  funext k
  apply List.ofFn_inj.mpr
  funext t
  simp only [List.get_eq_getElem, List.getElem_ofFn,
    Fin.val_cast]

end SymPlGH.Problem.GraphMatrix
