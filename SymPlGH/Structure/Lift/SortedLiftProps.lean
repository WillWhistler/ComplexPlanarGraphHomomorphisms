module

public import SymPlGH.Structure.Lift.SortedLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The sorted lift is lifted, and polynomial time descends from it

Lemma 20.5, last paragraph, and the value formulas of the lift in sorted mode, at every power
`k` meeting the test on both shores.
-/

noncomputable section

namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
open scoped BigOperators Classical

namespace Input

variable {l r : ℕ} (I : Input l r) (k : ℕ)

/-- The row copy set at index `k`. -/
abbrev EL := I.rows.E k (I.copiesL k)

/-- The column copy set at index `k`. -/
abbrev ER := I.cols.E k (I.copiesR k)

/-- The copy table of the sorted lift at index `k`. -/
abbrev copy := copyTable I.rows.A (I.EL k) (I.ER k) I.rows.w I.cols.w

/-- The transposed copy table is the column copy table. -/
theorem copy_transpose :
    transposeTable (I.copy k) = copyTable I.cols.A (I.ER k) (I.EL k) I.cols.w I.rows.w :=
  copyTable_transpose _ _ _ _ _

/-- The copy table of the sorted lift is a lifted table. -/
theorem liftedCopy (rankTest : RankTest I.rows.A) : LiftedTable (I.copy k) := by
  have ontoL := I.rows.E_surjective k (I.copiesL k)
  have ontoR := I.cols.E_surjective k (I.copiesR k)
  have posL : 0 < Fintype.card (I.rows.Copies k) := by
    obtain ⟨i, _⟩ := ontoL ⟨0, I.posL⟩
    exact Fin.pos i
  have posR : 0 < Fintype.card (I.cols.Copies k) := by
    obtain ⟨j, _⟩ := ontoR ⟨0, I.posR⟩
    exact Fin.pos j
  have countRow : rowClassCount (I.copy k) = rowClassCount I.rows.A :=
    rowClassCount_copyTable _ _ _ _ _ ontoL ontoR I.rows.w_ne_zero I.cols.w_ne_zero
  have countCol : rowClassCount (transposeTable (I.copy k)) = rowClassCount I.cols.A := by
    rw [I.copy_transpose]
    exact rowClassCount_copyTable _ _ _ _ _ ontoR ontoL I.cols.w_ne_zero I.rows.w_ne_zero
  have rank : (Matrix.of (I.copy k)).rank = (Matrix.of I.rows.A).rank :=
    rank_copyTable _ _ _ _ _ ontoL ontoR I.rows.w_ne_zero I.cols.w_ne_zero
  have test : RankTest I.rows.A := rankTest
  refine ⟨posL, posR, fun i j => ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, 1, one_ne_zero, ?_⟩
  · simp only [copyTable]
    exact mul_ne_zero (mul_ne_zero (I.rows.zeroFree _ _) (I.rows.w_ne_zero _))
      (I.cols.w_ne_zero _)
  · exact I.rows.rowUniform_copies k (I.copiesL k) (I.ER k) I.cols.w ontoR I.cols.w_ne_zero
  · rw [I.copy_transpose]
    exact I.cols.rowUniform_copies k (I.copiesR k) (I.EL k) I.rows.w ontoL I.rows.w_ne_zero
  · rw [countRow, countCol]
    exact test.1
  · rw [rank, countRow]
    exact test.2
  · exact I.rows.twins_copies k (I.copiesL k) (I.ER k) I.cols.w ontoR I.cols.w_ne_zero
  · rw [I.copy_transpose]
    exact I.cols.twins_copies k (I.copiesR k) (I.EL k) I.rows.w ontoL I.rows.w_ne_zero
  · intro i j
    simp only [div_one, copyTable, Shore.w]
    rw [I.rows.A_eq]
    set x := I.EL k i
    set y := I.ER k j
    have pos : (0 : ℝ) < (I.rows.ρ x y : ℝ) / ((I.rows.base x : ℝ) * (I.cols.base y : ℝ)) :=
      div_pos (by exact_mod_cast I.rows.ρ_pos _ _)
        (mul_pos (by exact_mod_cast I.rows.base_pos _) (by exact_mod_cast I.cols.base_pos _))
    have value : I.rows.φ x y * ((I.rows.ρ x y : ℚ) : ℂ) *
        ((I.rows.base x : ℚ) : ℂ)⁻¹ * ((I.cols.base y : ℚ) : ℂ)⁻¹ =
        I.rows.φ x y * (((I.rows.ρ x y : ℝ) /
          ((I.rows.base x : ℝ) * (I.cols.base y : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [value, norm_mul, I.rows.norm_φ, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pos]
    have rne : (((I.rows.ρ x y : ℝ) / ((I.rows.base x : ℝ) * (I.cols.base y : ℝ)) : ℝ) : ℂ)
        ≠ 0 := by exact_mod_cast pos.ne'
    rw [mul_div_assoc, div_self rne, mul_one]
    exact I.rows.φ_torsion _ _

/-- The sorted lift at exponent `k` is a lifted edge problem. -/
theorem lifted (rankTest : RankTest I.rows.A) : (I.lift k).Lifted := by
  show LiftedTable (fun i j => I.F.complexEmbedding ((I.liftPres k 0).block i j))
  have h : (fun i j => I.F.complexEmbedding ((I.liftPres k 0).block i j)) = I.copy k :=
    funext fun i => funext fun j => I.lift_block k i j
  rw [h]
  exact I.liftedCopy k rankTest

/-- Lemma 20.4, sorted mode: the costed query from the edge to its lift. -/
def toLiftQuery (hk : I.PowerOK k) :
    PublicFiniteQuery (EdgeProblem.sorted I.F I.B).member.2 (I.lift k).member.2 := by
  have e : pairedAmplitudePresentation (I.L (0 + 1)) (I.R (0 + 1)) (I.core 0)
      (fun a => I.rows.alg (I.rows.b a ^ (0 + 1))) (fun a => I.cols.alg (I.cols.b a ^ (0 + 1))) =
      unmarkedPresentation I.F I.B :=
    (I.paired_eq 0).trans (congrArg _ (funext fun x => funext fun y => I.raised_zero x y))
  have q := I.forwardQuery k 0 hk
  rw [e] at q
  exact q

/-- For an admissible exponent, a polynomial-time algorithm for the sorted lift gives one for the
    original sorted edge problem. -/
theorem fp_of_lift (hk : I.PowerOK k) (fp : HasPolynomialTimeAlgorithm (I.lift k).member.2) :
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2 :=
  hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ (I.toLiftQuery k hk) fp

end Input

end SymPlGH.Structure.SortedLift

end
