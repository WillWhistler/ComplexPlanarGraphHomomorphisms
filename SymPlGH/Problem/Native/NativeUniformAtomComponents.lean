module

public import SymPlGH.Problem.Native.NativeCodeUniformAtomRead
public import SymPlGH.Problem.WheelStochasticPartition
public import Mathlib.Analysis.Complex.Order

/-!
# Class averages of the common uniform atom

The common nonzero modulus and the projection equation fix the
sum of the moduli in each row. The uniform-vector equation
forces equality of each real part with its modulus. The
resulting stochastic projection reads the physical components.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder Classical

namespace SymPlGH.Core

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
/-- An orthogonal projection's diagonal is the squared norm
of its corresponding row. -/
theorem projection_diagonal_eq_sum_norm_sq (A : Matrix I I ℂ)
    (herm : A.IsHermitian) (idem : A * A = A) (i : I) :
    A i i = ((∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  calc
    A i i = (A * A) i i := congrArg (fun B : Matrix I I ℂ => B i i) idem.symm
    _ = _ := by
      rw [Matrix.mul_apply]
      change _ = Complex.ofRealHom (∑ j, ‖A i j‖ ^ 2)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have mate : star (A i j) = A j i :=
        congrArg (fun B : Matrix I I ℂ => B j i) (show Aᴴ = A from herm)
      rw [← mate, map_pow]
      change A i j * star (A i j) = (‖A i j‖ : ℂ) ^ 2
      exact Complex.mul_conj' _

/-- A Hermitian projection that fixes the uniform vector and
has one nonzero entry modulus is a uniform class average. -/
theorem exists_uniformClassAverage_of_commonModulus_projection (A : Matrix I I ℂ)
    (herm : A.IsHermitian) (idem : A * A = A)
    (uniform : A *ᵥ (1 : I → ℂ) = 1)
    (flat : ∀ i j k m, A i j ≠ 0 → A k m ≠ 0 → ‖A i j‖ = ‖A k m‖) :
    ∃ (classes : Setoid I) (size : ℕ), 0 < size ∧
      (∀ i, (matrixAverageClass classes i).card = size) ∧
      (∀ i j, classes.r i j ↔ A i j ≠ 0) ∧
      A = (matrixClassAverage classes).map Complex.ofReal := by
  have rows (i : I) : ∑ j, A i j = 1 := by
    simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using congrFun uniform i
  have diag := projection_diagonal_eq_sum_norm_sq A herm idem
  have diagLive (i : I) : A i i ≠ 0 := by
    intro zero
    have total : (∑ j, ‖A i j‖ ^ 2) = 0 := by
      simpa only [zero, Complex.zero_re, Complex.ofReal_re] using congrArg Complex.re (diag i).symm
    have allZero (j : I) : A i j = 0 := by
      have square := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖A i k‖)).mp
        total j (Finset.mem_univ j)
      exact norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using square))
    exact zero_ne_one (by simpa only [allZero, Finset.sum_const_zero] using rows i)
  let index := Classical.choice ‹Nonempty I›
  let κ := ‖A index index‖
  have live : 0 < κ := norm_pos_iff.mpr (diagLive index)
  have diagNorm (i : I) : (A i i).re = κ := by
    calc
      (A i i).re = ‖A i i‖ := by
        apply Complex.re_eq_norm.mpr
        rw [diag]
        exact Complex.zero_le_real.mpr (Finset.sum_nonneg (fun j _ => sq_nonneg _))
      _ = κ := flat i i index index (diagLive i) (diagLive index)
  have normSum (i : I) : ∑ j, ‖A i j‖ = 1 := by
    apply mul_left_cancel₀ live.ne'
    calc
      κ * (∑ j, ‖A i j‖) = ∑ j, κ * ‖A i j‖ := Finset.mul_sum _ _ _
      _ = ∑ j, ‖A i j‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases zero : A i j = 0
        · simp [zero]
        · rw [show ‖A i j‖ = κ from flat i j index index zero (diagLive index), pow_two]
      _ = (A i i).re := by rw [diag i, Complex.ofReal_re]
      _ = κ * 1 := by rw [diagNorm i, mul_one]
  have nonneg (i j : I) : 0 ≤ A i j := by
    apply Complex.re_eq_norm.mp
    have total : ∑ k, (‖A i k‖ - (A i k).re) = 0 := by
      rw [Finset.sum_sub_distrib, ← Complex.re_sum, rows, normSum, Complex.one_re, sub_self]
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      sub_nonneg.mpr (Complex.re_le_norm (A i k)))).mp total j (Finset.mem_univ j))).symm
  let B := A.map Complex.re
  have imagZero (i j : I) : A i j = (B i j : ℂ) := Complex.eq_re_of_ofReal_le (nonneg i j)
  have real_table : A = B.map Complex.ofReal := Matrix.ext imagZero
  have symmetric : B.IsSymm := by
    ext i j
    have mate := congrArg (fun T : Matrix I I ℂ => (T i j).re) (show Aᴴ = A from herm)
    exact mate
  have realIdem : IsIdempotentElem B := by
    change B * B = B
    have e := congrArg (fun T : Matrix I I ℂ => T.map Complex.re) idem
    rw [real_table, ← show (B * B).map Complex.ofRealHom =
      B.map Complex.ofReal * B.map Complex.ofReal from Matrix.map_mul] at e
    exact e
  have stochastic : B ∈ rowStochastic ℝ I := by
    apply mem_rowStochastic_iff_sum.mpr
    refine ⟨fun i j => (Complex.le_def.mp (nonneg i j)).1, ?_⟩
    intro i
    change (∑ j, (A i j).re) = 1
    rw [← Complex.re_sum, rows, Complex.one_re]
  obtain ⟨classes, support, avg⟩ :=
    exists_classAverage_of_symmetric_rowStochastic_idempotent B stochastic symmetric realIdem
  have inverseSize (i : I) : κ = ((matrixAverageClass classes i).card : ℝ)⁻¹ := by
    simpa only [show B i i = κ from diagNorm i, matrixClassAverage, ite_eq_left (classes.refl i)]
      using congrArg (fun M : Matrix I I ℝ => M i i) avg
  refine ⟨classes,(matrixAverageClass classes index).card,?_,?_,?_,?_⟩
  · exact Finset.card_pos.mpr ⟨index,(mem_matrixAverageClass classes).mpr (classes.refl index)⟩
  · intro i
    exact Nat.cast_injective (inv_injective ((inverseSize i).symm.trans (inverseSize index)))
  · intro i j
    rw [support]
    exact ⟨fun h z => h.ne' (by rw [show B i j = (A i j).re from rfl,z,Complex.zero_re]),
      fun h => lt_of_le_of_ne (Complex.le_def.mp (nonneg i j)).1
        (fun z => h (by rw [imagZero i j,← z,Complex.ofReal_zero]))⟩
  · exact real_table.trans (congrArg (fun M : Matrix I I ℝ => M.map Complex.ofReal) avg)

end SymPlGH.Core

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

/-- The components are the nonzero support classes of the
physically placed common uniform atom. -/
theorem exists_nativeUniformAtomComponents (a₀ : Fin C.split.blockCount)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite) :
    ∃ (classes : Setoid I) (size : ℕ), 0 < size ∧
      (∀ i, (matrixAverageClass classes i).card = size) ∧
      (∀ i j, classes.r i j ↔ C.split.codeAtom a₀ i j ≠ 0) ∧
      C.split.codeAtom a₀ = (matrixClassAverage classes).map Complex.ofReal :=
  exists_uniformClassAverage_of_commonModulus_projection _
    (C.split.codeAtom_hermitian a₀) ((C.split.codeAtom_mul a₀ a₀).trans (ite_eq_left rfl))
    ((line a₀).trans (ite_eq_left rfl))
    (fun _ _ _ _ => C.uniformAtom_norm_eq_of_finite_binary a₀ line typed complete finite)

end SymPlGH.TwoSorted.NativeUniformCodeModel
