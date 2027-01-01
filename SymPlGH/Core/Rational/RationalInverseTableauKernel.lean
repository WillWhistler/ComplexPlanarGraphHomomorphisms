module

public import SymPlGH.Core.Rational.RationalInverseTableau

/-!
# Inverse relation from homogeneous tableau kernels

The kernel of `[M | I]` consists of pairs `(v, -M v)`. If another
two-block tableau has the same homogeneous solutions, its blocks
`L,R` obey `L = R * M`. This recovers the inverse invariant directly
from a Gaussian solution-preservation theorem.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {n : ℕ}

/-- Multiplication by a joined tableau splits into its two blocks. -/
theorem rationalInverseTableau_mulVec_append
    (left right : Matrix (Fin n) (Fin n) ℚ)
    (first second : Fin n → ℚ) :
    (rationalInverseTableau left right).mulVec
        (Fin.append first second) =
      left.mulVec first + right.mulVec second := by
  funext row
  simp only [Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, rationalInverseTableau,
    Fin.append_left, Fin.append_right, Pi.add_apply]

/-- A zero-RHS rational system is exactly a matrix kernel equation. -/
theorem rationalSystem_zero_iff_mulVec_zero
    (A : Matrix (Fin n) (Fin (n + n)) ℚ)
    (v : Fin (n + n) → ℚ) :
    RationalSystem A 0 v ↔ A.mulVec v = 0 := by
  constructor
  · intro h
    funext row
    exact h row
  · intro h row
    exact congrFun h row

/-- Equality of the homogeneous solution sets of `[L | R]` and
`[M | I]` forces the inverse tableau relation `L = R * M`. -/
theorem rationalInverseRowRelation_of_solution_equiv
    (M left right : Matrix (Fin n) (Fin n) ℚ)
    (hsolutions : ∀ x : Fin (n + n) → ℚ,
      RationalSystem (rationalInverseTableau left right) 0 x ↔
        RationalSystem (rationalInverseTableau M 1) 0 x) :
    RationalInverseRowRelation M left right := by
  have hvec (v : Fin n → ℚ) :
      left.mulVec v = right.mulVec (M.mulVec v) := by
    let x := Fin.append v (-(M.mulVec v))
    have horiginal :
        RationalSystem (rationalInverseTableau M 1) 0 x := by
      rw [rationalSystem_zero_iff_mulVec_zero]
      simp [x, rationalInverseTableau_mulVec_append]
    have hresult := (hsolutions x).mpr horiginal
    rw [rationalSystem_zero_iff_mulVec_zero] at hresult
    rw [rationalInverseTableau_mulVec_append] at hresult
    have hzero :
        left.mulVec v - right.mulVec (M.mulVec v) = 0 := by
      simpa only [x, Matrix.mulVec_neg,
        sub_eq_add_neg] using hresult
    exact sub_eq_zero.mp hzero
  unfold RationalInverseRowRelation
  ext row column
  have hcolumn := congrFun (hvec (Pi.single column 1)) row
  rw [Matrix.mulVec_mulVec] at hcolumn
  simpa only [Matrix.mulVec_single_one,
    Matrix.col_apply] using hcolumn

/-- Kernel equivalence with `[M | I]` makes the transformed right
block nonsingular. -/
theorem rationalInverseTableau_right_det_ne_zero
    (M left right : Matrix (Fin n) (Fin n) ℚ)
    (hsolutions : ∀ x : Fin (n + n) → ℚ,
      RationalSystem (rationalInverseTableau left right) 0 x ↔
        RationalSystem (rationalInverseTableau M 1) 0 x) :
    right.det ≠ 0 := by
  have hker (w : Fin n → ℚ)
      (hw : right.mulVec w = 0) : w = 0 := by
    let x := Fin.append (0 : Fin n → ℚ) w
    have hresult :
        RationalSystem (rationalInverseTableau left right) 0 x := by
      rw [rationalSystem_zero_iff_mulVec_zero]
      simpa only [x, rationalInverseTableau_mulVec_append,
        Matrix.mulVec_zero, zero_add] using hw
    have horiginal := (hsolutions x).mp hresult
    rw [rationalSystem_zero_iff_mulVec_zero] at horiginal
    simpa only [x, rationalInverseTableau_mulVec_append,
      Matrix.mulVec_zero, Matrix.one_mulVec, zero_add] using
      horiginal
  have hinj : Function.Injective right.mulVec := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det right).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- When `M` is nonsingular, kernel equivalence also keeps the
transformed left block nonsingular. -/
theorem rationalInverseTableau_left_det_ne_zero
    (M left right : Matrix (Fin n) (Fin n) ℚ)
    (hM : M.det ≠ 0)
    (hsolutions : ∀ x : Fin (n + n) → ℚ,
      RationalSystem (rationalInverseTableau left right) 0 x ↔
        RationalSystem (rationalInverseTableau M 1) 0 x) :
    left.det ≠ 0 := by
  have hrelation := rationalInverseRowRelation_of_solution_equiv
    M left right hsolutions
  change left = right * M at hrelation
  rw [hrelation, Matrix.det_mul]
  exact mul_ne_zero
    (rationalInverseTableau_right_det_ne_zero
      M left right hsolutions) hM

/-- A nonsingular square matrix cannot have a zero row in a proper
suffix. -/
theorem rationalInverse_rank_eq_of_zero_tail
    (left : Matrix (Fin n) (Fin n) ℚ)
    (rank : ℕ) (hrank : rank ≤ n)
    (hdet : left.det ≠ 0)
    (hzero : ∀ row : Fin n, rank ≤ row.val →
      ∀ column : Fin n, left row column = 0) :
    rank = n := by
  by_contra hne
  have hlt : rank < n := by omega
  let row : Fin n := ⟨rank, hlt⟩
  exact hdet (Matrix.det_eq_zero_of_row_eq_zero
    row (hzero row le_rfl))

end SymPlGH.Core
