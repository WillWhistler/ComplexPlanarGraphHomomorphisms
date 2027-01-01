module

public import SymPlGH.Problem.HadamardDualRelations
public import SymPlGH.Core.Matrix.MatrixClassAverageRange

/-!
# Certifying a uniform Hadamard dual by class sizes

A proposed dual relation already fills the nonnegative diamond's
row mass when the two uniform widths multiply to the ambient
order. This gives the exact class-projector diamond and excludes
any additional dual pairs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Uniformity of the sizes of the classes of an equivalence. -/
def ClassAverageWidth (classes : Setoid C) (width : ℕ) : Prop :=
  ∀ i, (matrixAverageClass classes i).card = width

omit [DecidableEq C] in
/-- A class averaging of uniform width is positive semidefinite. -/
theorem classAverage_posSemidef_of_width
    (classes : Setoid C) (width : ℕ) (uniform : ClassAverageWidth classes width) :
    (matrixClassAverage classes).PosSemidef := by
  let Q := Quotient classes
  let U : Matrix Q Q ℝ := ((width : ℝ)⁻¹) • (1 : Matrix Q Q ℝ)
  have expansion : matrixClassAverage classes = U.submatrix (Quotient.mk classes) (Quotient.mk classes) := by
    ext i j
    simp only [matrixClassAverage, uniform i, Matrix.submatrix_apply, U, Matrix.smul_apply,
      Matrix.one_apply, Quotient.eq, smul_eq_mul]
    by_cases related : classes.r i j <;> simp only [related, ite_true, ite_false, mul_one, mul_zero]
  rw [expansion]
  exact ((Matrix.PosSemidef.one : (1 : Matrix Q Q ℝ).PosSemidef).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))).submatrix (Quotient.mk classes)

omit [DecidableEq C] in
/-- The trace of the class average is the number of classes divided by the width. -/
theorem classAverage_trace_of_width (classes : Setoid C) (width : ℕ)
    (same : ClassAverageWidth classes width) :
    (matrixClassAverage classes).trace = (Fintype.card C : ℝ) * (width : ℝ)⁻¹ := by
  unfold ClassAverageWidth at same
  simp only [Matrix.trace, Matrix.diag, matrixClassAverage, ite_eq_left (classes.refl _),
    same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A phase-constant vector is fixed by the class projector and
therefore gives the ambient order as its diamond quadratic form. -/
theorem realOppositeDiamond_classAverage_eq_order_of_dual
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard) (classes : Setoid C)
    (i j : C) (related : (hadamardColumnDual H hadamard classes).r i j) :
    realOppositeDiamond H (matrixClassAverage classes) i j = Fintype.card C := by
  let z (a : C) := diamondColumnPhase H j i a
  have fixed : ((matrixClassAverage classes).map (algebraMap ℝ ℂ)) *ᵥ z = z :=
    (matrixClassAverage_map_mulVec_eq_self_iff classes z).mpr related
  have cast : algebraMap ℝ ℂ = Complex.ofRealHom := rfl
  have value := oppositeDiamond_eq_dotProduct_mulVec H (matrixClassAverage classes) i j
  change oppositeDiamond H (matrixClassAverage classes) i j = _ at value
  have quadratic : oppositeDiamond H (matrixClassAverage classes) i j =
      star z ⬝ᵥ (((matrixClassAverage classes).map (algebraMap ℝ ℂ)) *ᵥ z) := by
    simpa only [cast, z, diamondColumnPhase, mul_comm] using value
  change (oppositeDiamond H (matrixClassAverage classes) i j).re = _
  rw [quadratic, fixed]
  have each (a : C) : star (z a) * z a = 1 := by
    rw [mul_comm]
    change z a * (starRingEnd ℂ) (z a) = 1
    rw [Complex.mul_conj, normSq_diamondColumnPhase H hadamard, Complex.ofReal_one]
  simp only [dotProduct, Pi.star_apply, each, Finset.sum_const, Finset.card_univ, nsmul_one, Complex.natCast_re]

/-- A proposed uniform subrelation of the dual is the whole dual
once its width and the source width multiply to the order. -/
theorem dual_eq_of_available_uniform_widths
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (X Y : Setoid C) (a b : ℕ) (a_pos : 0 < a)
    (widthX : ClassAverageWidth X a) (widthY : ClassAverageWidth Y b)
    (included : Y ≤ hadamardColumnDual H hadamard X) (size : a*b = Fintype.card C) :
    hadamardColumnDual H hadamard X = Y ∧
      ∀ i j, realOppositeDiamond H (matrixClassAverage X) i j =
        if Y.r i j then (Fintype.card C : ℝ) else 0 := by
  let A := matrixClassAverage X
  let D := realOppositeDiamond H A
  let order := (Fintype.card C : ℝ)
  have psd := classAverage_posSemidef_of_width X a widthX
  have sum (i : C) : ∑ j, D i j = order * b := by
    rw [show ∑ j, D i j = _ from realOppositeDiamond_rowSum H A hadamard i,
      show A.trace = order * (a : ℝ)⁻¹ from classAverage_trace_of_width X a widthX]
    have product : (a : ℝ) * b = order := by
      change (a : ℝ) * b = (Fintype.card C : ℝ)
      exact_mod_cast size
    have nz : (a : ℝ) ≠ 0 := by exact_mod_cast a_pos.ne'
    have div : order * (a : ℝ)⁻¹ = b := calc
      _ = ((a : ℝ) * b) * (a : ℝ)⁻¹ := by rw [product]
      _ = b * ((a : ℝ) * (a : ℝ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ nz, mul_one]
    rw [div]
  have each (i j : C) : D i j = if Y.r i j then order else 0 := by
    have below (j : C) (_ : j ∈ Finset.univ) : (if Y.r i j then order else 0) ≤ D i j := by
      by_cases related : Y.r i j
      · rw [ite_eq_left related]
        exact (realOppositeDiamond_classAverage_eq_order_of_dual H hadamard X i j (included related)).ge
      · rw [ite_eq_right related]
        exact realOppositeDiamond_nonnegative H A psd _ _
    have indicator : (∑ j : C, if Y.r i j then order else 0) = order * b := by
      rw [← Finset.sum_filter]
      change (∑ j ∈ matrixAverageClass Y i, order) = _
      rw [Finset.sum_const, widthY i, nsmul_eq_mul, mul_comm]
    exact ((Finset.sum_eq_sum_iff_of_le below).mp (indicator.trans (sum i).symm) j (Finset.mem_univ j)).symm
  refine ⟨le_antisymm ?_ included,each⟩
  intro i j related
  by_contra absent
  have order_pos : 0 < order := by
    let : Nonempty C := ⟨i⟩
    change (0 : ℝ) < Fintype.card C
    exact_mod_cast (Fintype.card_pos (α := C))
  have read := realOppositeDiamond_classAverage_eq_order_of_dual H hadamard X i j related
  change D i j = order at read
  rw [each i j, ite_eq_right absent] at read
  exact order_pos.ne' read.symm

end SymPlGH.TwoSorted
