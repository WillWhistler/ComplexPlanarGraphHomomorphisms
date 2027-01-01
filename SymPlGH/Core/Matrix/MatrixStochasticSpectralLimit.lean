module

public import SymPlGH.Core.Matrix.MatrixStochasticClassAverage
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# The limit of a positive stochastic matrix

A positive semidefinite doubly stochastic matrix has eigenvalues in
the unit interval. Its powers converge to an exact class average.
Each positive transition of the original matrix stays in one class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open Matrix Filter
open scoped Classical Matrix Topology BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem eigenvalue_le_one_of_doublyStochastic {A : Matrix I I ℝ} (stochastic : A ∈ doublyStochastic ℝ I)
    (h : A.IsHermitian) (i : I) : h.eigenvalues i ≤ 1 := by
  let v : I → ℝ := ⇑(h.eigenvectorBasis i)
  have live : ∃ k, v k ≠ 0 := by
    by_contra! dead
    have zero : v = 0 := funext dead
    have read := h.star_eigenvectorUnitary_mulVec i
    change _ *ᵥ v = _ at read
    rw [zero,Matrix.mulVec_zero] at read
    have atI := congrFun read i
    simp at atI
  obtain ⟨k,nonzero⟩ := live
  obtain ⟨m,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset I) (fun j => |v j|)
    ⟨k,Finset.mem_univ k⟩
  have positive : 0 < |v m| := (abs_pos.mpr nonzero).trans_le (maximal k (Finset.mem_univ k))
  have eig : (∑ j, A m j * v j) = h.eigenvalues i * v m := congrFun (h.mulVec_eigenvectorBasis i) m
  have bound : |∑ j, A m j * v j| ≤ |v m| := calc
    _ ≤ ∑ j, |A m j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, A m j * |v m| := by
      apply Finset.sum_le_sum
      intro j _
      have nn : 0 ≤ A m j := nonneg_of_mem_doublyStochastic stochastic
      rw [abs_mul,abs_of_nonneg nn]
      exact mul_le_mul_of_nonneg_left (maximal j (Finset.mem_univ j)) nn
    _ = _ := by rw [← Finset.sum_mul,sum_row_of_mem_doublyStochastic stochastic,one_mul]
  rw [eig,abs_mul] at bound
  have compared : |v m| * |h.eigenvalues i| ≤ |v m| * 1 := by
    rw [mul_comm |v m| |h.eigenvalues i|,mul_one]
    exact bound
  exact (le_abs_self _).trans ((mul_le_mul_iff_right₀ positive).mp compared)

/-- The powers converge to class averaging, with the diagonal and
support of the limit arising from the stochastic laws. -/
theorem exists_classAverage_of_posSemidef_stochastic_powers (A : Matrix I I ℝ)
    (positive : A.PosSemidef) (stochastic : A ∈ doublyStochastic ℝ I) :
    ∃ classes : Setoid I, (∀ i j, Tendsto (fun n : ℕ => (A^n) i j) atTop (𝓝 (matrixClassAverage classes i j))) ∧
      (∀ i j, 0 < A i j → classes.r i j) ∧ matrixClassAverage classes * A = matrixClassAverage classes := by
  let h := positive.isHermitian
  let U := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) h.eigenvectorUnitary
  let eigenvalues := h.eigenvalues
  let m (i : I) : ℝ := if eigenvalues i = 1 then 1 else 0
  let L := U (Matrix.diagonal m)
  have powers (n : ℕ) : A^n = U (Matrix.diagonal (fun i => eigenvalues i ^ n)) := by
    calc
      _ = (U (Matrix.diagonal eigenvalues))^n := congrArg (· ^ n) h.spectral_theorem
      _ = _ := by rw [← map_pow,Matrix.diagonal_pow]; rfl
  have entries (f : I → ℝ) (i j : I) :
      U (Matrix.diagonal f) i j = ∑ k, h.eigenvectorUnitary i k * f k * star (h.eigenvectorUnitary j k) := by
    simp only [U,Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.star_apply]
  have converges (i j : I) : Tendsto (fun n : ℕ => (A^n) i j) atTop (𝓝 (L i j)) := by
    simp_rw [powers, L,entries]
    apply tendsto_finsetSum
    intro k _
    have mode : Tendsto (fun n : ℕ => eigenvalues k ^ n) atTop (𝓝 (m k)) := by
      by_cases stationary : eigenvalues k = 1
      · simpa only [stationary,one_pow,m,ite_true] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      · have lt : eigenvalues k < 1 := lt_of_le_of_ne (eigenvalue_le_one_of_doublyStochastic stochastic h k) stationary
        simpa only [m,stationary,ite_false] using tendsto_pow_atTop_nhds_zero_of_lt_one (positive.eigenvalues_nonneg k) lt
    exact (mode.const_mul _).mul_const _
  have idem : L * L = L := by
    dsimp only [L]
    rw [← map_mul,Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases fixed : eigenvalues i = 1 <;> simp [m,fixed]
  have preserved : L * A = L := by
    calc
      _ = L * U (Matrix.diagonal eigenvalues) := congrArg (L * ·) h.spectral_theorem
      _ = _ := by
        dsimp only [L]
        rw [← map_mul,Matrix.diagonal_mul_diagonal]
        congr 2
        funext i
        by_cases fixed : eigenvalues i = 1 <;> simp [m,fixed]
  have lStochastic : L ∈ doublyStochastic ℝ I := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun i j => ge_of_tendsto' (converges i j) (fun n => nonneg_of_mem_doublyStochastic (pow_mem stochastic n)),?_,?_⟩
    · intro i
      have sumLimit := tendsto_finsetSum (s := Finset.univ) (fun j _ => converges i j)
      have same : (fun n : ℕ => ∑ j, (A^n) i j) = fun _ => (1 : ℝ) :=
        funext fun n => sum_row_of_mem_doublyStochastic (pow_mem stochastic n) i
      rw [same] at sumLimit
      exact tendsto_nhds_unique sumLimit tendsto_const_nhds
    · intro j
      have sumLimit := tendsto_finsetSum (s := Finset.univ) (fun i _ => converges i j)
      have same : (fun n : ℕ => ∑ i, (A^n) i j) = fun _ => (1 : ℝ) :=
        funext fun n => sum_col_of_mem_doublyStochastic (pow_mem stochastic n) j
      rw [same] at sumLimit
      exact tendsto_nhds_unique sumLimit tendsto_const_nhds
  have transposeEq : Lᵀ = L := by
    change (U (Matrix.diagonal m))ᵀ = U (Matrix.diagonal m)
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose,← map_star]
    apply congrArg U
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,star_trivial]
  have symmetric (i j : I) : L j i = L i j := congrArg (fun M : Matrix I I ℝ => M i j) transposeEq
  have diagonal (i : I) : 0 < L i i := by
    have live : ∃ j, 0 < L i j := by
      by_contra! dead
      have vanishes : ∑ j, L i j = 0 := Finset.sum_eq_zero (fun j _ => le_antisymm (dead j)
        (nonneg_of_mem_doublyStochastic lStochastic))
      exact one_ne_zero ((sum_row_of_mem_doublyStochastic lStochastic i).symm.trans vanishes)
    obtain ⟨j,pos⟩ := live
    have read : (∑ k, L i k * L k i) = L i i := congrArg (fun M : Matrix I I ℝ => M i i) idem
    rw [← read]
    have reflected : 0 < L j i := (symmetric i j).symm ▸ pos
    apply (mul_pos pos reflected).trans_le
    exact Finset.single_le_sum (f := fun k => L i k * L k i)
      (fun k _ => mul_nonneg (nonneg_of_mem_doublyStochastic lStochastic)
      (nonneg_of_mem_doublyStochastic lStochastic)) (Finset.mem_univ j)
  have gram : Lᵀ * L = L := by rw [transposeEq,idem]
  obtain ⟨_,classes,part,eq⟩ := exists_classAverage_of_stochastic_gram_idempotent L lStochastic diagonal
    (by rw [gram,idem])
  refine ⟨classes,?_ ,?_,?_⟩
  · rw [← eq]
    exact converges
  · intro i j pos
    apply (part i j).mpr
    rw [gram,← preserved,Matrix.mul_apply]
    exact (mul_pos (diagonal i) pos).trans_le (Finset.single_le_sum (f := fun k => L i k * A k j) (fun k _ =>
      mul_nonneg (nonneg_of_mem_doublyStochastic lStochastic) (nonneg_of_mem_doublyStochastic stochastic))
      (Finset.mem_univ i))
  · rw [← eq,preserved]

end SymPlGH.Core
