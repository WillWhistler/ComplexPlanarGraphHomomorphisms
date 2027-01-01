module

public import SymPlGH.Problem.Native.NativeUniformAtomComponents
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Flat projection blocks from the physical sum of squares

The physical sum of squares is stochastic. Equal traces
and the uniform averaging atom fix the number of atoms.
The diagonal variance and the mass of each uniform class
then attain their bounds at the same time.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Matrix
open scoped Matrix Classical

variable {I G : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype G]

/-- The nonnegative physical read of the projection channel. -/
def projectionSchurRead (P : G → Matrix I I ℂ) (i j : I) : ℝ :=
  ∑ g, ‖P g i j‖ ^ 2

omit [DecidableEq I] [Nonempty I] in
private theorem projection_entry_norm_sq_le (A : Matrix I I ℂ)
    (herm : A.IsHermitian) (idem : A*A = A) (i j : I) :
    ‖A i j‖ ^ 2 ≤ (A i i).re * (A j j).re := by
  have entry : A i j = ∑ t, A i t * star (A j t) := by
    calc
      _ = (A*A) i j := congrArg (fun Q : Matrix I I ℂ => Q i j) idem.symm
      _ = _ := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro t _
        have mate : star (A j t) = A t j :=
          congrArg (fun Q : Matrix I I ℂ => Q t j) (show Aᴴ = A from herm)
        rw [mate]
  have bound : ‖A i j‖ ≤ ∑ t, ‖A i t‖ * ‖A j t‖ := by
    simpa only [← norm_star (A j _), ← norm_mul] using
      (calc
        ‖A i j‖ = ‖∑ t, A i t * star (A j t)‖ := congrArg norm entry
        _ ≤ ∑ t, ‖A i t * star (A j t)‖ := norm_sum_le _ _)
  have row (x : I) : (∑ t, ‖A x t‖ ^ 2) = (A x x).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re
      (projection_diagonal_eq_sum_norm_sq A herm idem x).symm
  calc
    _ ≤ (∑ t, ‖A i t‖ * ‖A j t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) bound 2
    _ ≤ (∑ t, ‖A i t‖^2) * ∑ t, ‖A j t‖^2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [row i,row j]

/-- A flat nonzero physical read determines the identical
component supports and constant diagonals of all atoms. -/
theorem flat_projection_atoms_of_physicalSchur (P : G → Matrix I I ℂ)
    (herm : ∀ g, (P g).IsHermitian) (idem : ∀ g, P g * P g = P g)
    (total : ∑ g, P g = 1) (vacuum : G) (traceEq : ∀ g, (P g).trace = (P vacuum).trace)
    (classes : Setoid I) (size : ℕ) (positive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (uniform : P vacuum = (matrixClassAverage classes).map Complex.ofReal)
    (flat : ∀ i j k m, projectionSchurRead P i j ≠ 0 → projectionSchurRead P k m ≠ 0 →
      projectionSchurRead P i j = projectionSchurRead P k m) :
    Fintype.card G = size ∧
      (∀ g i, P g i i = ((size : ℂ)⁻¹)) ∧
      (∀ g i j, ¬ classes.r i j → P g i j = 0) ∧
      (∀ g i j, classes.r i j → ‖P g i j‖ = (size : ℝ)⁻¹) := by
  let κ : ℝ := (size : ℝ)⁻¹
  let S := projectionSchurRead P
  let diagonal (g : G) (i : I) := (P g i i).re
  have sizePos : 0 < (size : ℝ) := Nat.cast_pos.mpr positive
  have κpos : 0 < κ := inv_pos.mpr sizePos
  have κmass : (size : ℝ)*κ = 1 := mul_inv_cancel₀ sizePos.ne'
  have uniformEntry (i j : I) :
      P vacuum i j = if classes.r i j then (κ : ℂ) else 0 := by
    rw [uniform]
    change Complex.ofReal (matrixClassAverage classes i j) = _
    by_cases same : classes.r i j <;>
      simp only [matrixClassAverage,same,ite_true,ite_false,sizes,Complex.ofReal_zero,κ]
  have uniformTrace : (P vacuum).trace =
      (Fintype.card I : ℂ) * (size : ℂ)⁻¹ := by
    simp only [Matrix.trace,Matrix.diag,uniformEntry,ite_eq_left (classes.refl _),
      Finset.sum_const, Finset.card_univ,nsmul_eq_mul,κ,Complex.ofReal_inv,Complex.ofReal_natCast]
  have traceMass := congrArg Matrix.trace total
  rw [Matrix.trace_sum,Matrix.trace_one] at traceMass
  simp only [traceEq,uniformTrace,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at traceMass
  have sizeLive : (size : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have coloursLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have count : Fintype.card G = size := by
    apply Nat.cast_injective (R := ℂ)
    apply mul_right_cancel₀ coloursLive
    calc
      _ = ((Fintype.card G : ℂ) * ((Fintype.card I : ℂ) * (size : ℂ)⁻¹)) * size := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ sizeLive, mul_one]
      _ = _ := by rw [traceMass,mul_comm]
  have diagonalSum (i : I) : (∑ g, diagonal g i) = 1 := by
    have entry := congrArg (fun Q : Matrix I I ℂ => (Q i i).re) total
    simpa only [diagonal,Matrix.sum_apply,Complex.re_sum,Matrix.one_apply_eq,Complex.one_re] using entry
  have diagonalReal (g : G) (i : I) : P g i i = (diagonal g i : ℂ) := by
    have d := projection_diagonal_eq_sum_norm_sq (P g) (herm g) (idem g) i
    have re := congrArg Complex.re d
    rw [Complex.ofReal_re] at re
    exact d.trans (congrArg Complex.ofReal re.symm)
  have rowEnergy (g : G) (i : I) : (∑ j, ‖P g i j‖^2) = diagonal g i := by
    simpa only [Complex.ofReal_re,diagonal] using congrArg Complex.re
      (projection_diagonal_eq_sum_norm_sq (P g) (herm g) (idem g) i).symm
  have normalized (i : I) : (∑ j, S i j) = 1 := by
    change (∑ j, ∑ g, ‖P g i j‖^2) = 1
    rw [Finset.sum_comm]
    simp only [rowEnergy,diagonalSum]
  have nonnegative (i j : I) : 0 ≤ S i j := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have variance (i : I) : (∑ g, (diagonal g i - κ)^2) = S i i - κ := by
    have expanded (g : G) :
        (diagonal g i - κ)^2 = diagonal g i ^ 2 - (2*κ)*diagonal g i + κ^2 := by ring
    have squareMass : (size : ℝ)*κ^2 = κ := by rw [pow_two,← mul_assoc,κmass,one_mul]
    have normSq (g : G) : ‖P g i i‖^2 = diagonal g i ^ 2 := by
      rw [diagonalReal g i,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    change (∑ g, (diagonal g i - κ)^2) = (∑ g, ‖P g i i‖^2) - κ
    simp only [expanded,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      diagonalSum,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,squareMass,normSq]
    ring
  have lower (i : I) : κ ≤ S i i :=
    sub_nonneg.mp ((variance i) ▸ Finset.sum_nonneg (fun g _ => sq_nonneg (diagonal g i - κ)))
  have positiveWithin (i j : I) (same : classes.r i j) : 0 < S i j := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun g _ => sq_nonneg ‖P g i j‖) (Finset.mem_univ vacuum))
    rw [uniformEntry i j,ite_eq_left same,Complex.norm_real,Real.norm_eq_abs,abs_of_pos κpos]
    exact sq_pos_of_ne_zero κpos.ne'
  have classMass (i : I) : (∑ j ∈ matrixAverageClass classes i, S i j) = (size : ℝ)*S i i := by
    calc
      _ = ∑ j ∈ matrixAverageClass classes i, S i i := by
        apply Finset.sum_congr rfl
        intro j member
        exact flat i j i i (positiveWithin i j ((mem_matrixAverageClass classes).mp member)).ne'
          (κpos.trans_le (lower i)).ne'
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,sizes]
  have fixed (i : I) : S i i = κ := by
    apply le_antisymm _ (lower i)
    have mass := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (matrixAverageClass classes i))
      (fun j _ _ => nonnegative i j)
    rw [classMass,normalized,← κmass] at mass
    exact le_of_mul_le_mul_left mass sizePos
  have read (i j : I) : S i j = if classes.r i j then κ else 0 := by
    by_cases same : classes.r i j
    · rw [ite_eq_left same,← fixed i]
      exact flat i j i i (positiveWithin i j same).ne' (κpos.trans_le (lower i)).ne'
    · rw [ite_eq_right same]
      have outside : j ∉ matrixAverageClass classes i := fun h => same ((mem_matrixAverageClass classes).mp h)
      have bound := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (insert j (matrixAverageClass classes i))) (fun t _ _ => nonnegative i t)
      rw [Finset.sum_insert outside,classMass,fixed,κmass,normalized] at bound
      linarith [nonnegative i j]
  have diagFixed (g : G) (i : I) : diagonal g i = κ := by
    have rowVariance := variance i
    rw [fixed,sub_self] at rowVariance
    have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (diagonal k i - κ))).mp
      rowVariance g (Finset.mem_univ g)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using zero))
  refine ⟨count,?_,?_,?_⟩
  · intro g i
    rw [diagonalReal g i,diagFixed]
    simp only [κ,Complex.ofReal_inv,Complex.ofReal_natCast]
  · intro g i j outside
    have totalZero := (read i j).trans (ite_eq_right outside)
    have single := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖P k i j‖)).mp
      totalZero g (Finset.mem_univ g)
    exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using single))
  · intro g i j same
    have bound (a : G) : ‖P a i j‖^2 ≤ κ^2 := by
      have h := projection_entry_norm_sq_le (P a) (herm a) (idem a) i j
      change _ ≤ diagonal a i * diagonal a j at h
      simpa only [diagFixed,pow_two] using h
    have deficit : (∑ a, (κ^2 - ‖P a i j‖^2)) = 0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]
      change (size : ℝ)*κ^2 - S i j = 0
      rw [pow_two,← mul_assoc,κmass,one_mul,read,ite_eq_left same,sub_self]
    have equal := sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
      sub_nonneg.mpr (bound a))).mp deficit g (Finset.mem_univ g))
    exact le_antisymm (le_of_sq_le_sq equal.symm.le κpos.le)
      (le_of_sq_le_sq equal.le (norm_nonneg _))

end SymPlGH.Core
