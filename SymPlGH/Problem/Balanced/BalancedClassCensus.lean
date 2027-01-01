module

public import SymPlGH.Problem.Balanced.BalancedCorrelationClassGram
public import Mathlib.Analysis.Convex.Birkhoff
public import SymPlGH.Core.Matrix.MatrixStochasticClassAverage
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.Hall.Finite

/-!
# The real stochastic class matrix

The squared-correlation class matrix is symmetric and has
diagonal equal to the mask size. Its row sum is the square of
that size. The normalized real matrix and its complexification
give the same coordinate table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

/-- For a Hadamard matrix `H`, the balanced correlation at `(i, s, i, t)` is `1` if `s = t` and `0`
    otherwise. -/
theorem balancedCorrelation_sameFirst (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (i s t : I) :
    balancedCorrelation H i s i t = (1 : Matrix I I ℂ) t s := by
  let q : ℂ := Fintype.card I
  have live : q ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have point (x : I) :
      H x i * H x s * star (H x i) * star (H x t) = star (H x t) * H x s := by
    calc
      _ = (H x i * star (H x i)) * (star (H x t) * H x s) := by ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem (hadamard.apply_mem x i),one_mul]
  simp only [balancedCorrelation,point]
  change q⁻¹ * (Hᴴ * H) t s = _
  rw [hadamard.conjTranspose_mul,Matrix.smul_apply,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ live,one_mul]

/-- For a Hadamard matrix, the diagonal class correlation is the size of the class. -/
theorem balancedClassCorrelation_diag (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I) (i : I) :
    balancedClassCorrelation H S i i = (S.card : ℂ) := by
  simp only [balancedClassCorrelation,Matrix.of_apply,balancedCorrelation_sameFirst H hadamard,Matrix.one_apply]
  have fibre (s : S) : (∑ t : S, (if t.val = s.val then (1 : ℂ) else 0) *
      star (if t.val = s.val then (1 : ℂ) else 0)) = 1 := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ off
      simp [off]
    · simp
  calc
    _ = ∑ _ : S, (1 : ℂ) := Finset.sum_congr rfl (fun s _ => fibre s)
    _ = _ := by simp

omit [DecidableEq I] in
/-- The class correlation matrix is symmetric. -/
theorem balancedClassCorrelation_symm (H : Matrix I I ℂ) (S : Finset I) (i j : I) :
    balancedClassCorrelation H S i j = balancedClassCorrelation H S j i := by
  unfold balancedClassCorrelation
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  rw [← balancedCorrelation_conjugate H i s.val j t.val,star_star,mul_comm]

/-- For a Hadamard matrix, every row of the class correlation matrix sums to the square of the
    class size. -/
theorem balancedClassCorrelation_rowSum (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I) (i : I) :
    (∑ j, balancedClassCorrelation H S i j) = (S.card : ℂ)^2 := by
  let term (j : I) (s t : S) := balancedCorrelation H i s.val j t.val * star (balancedCorrelation H i s.val j t.val)
  have line (s t : S) : (∑ j, term j s t) = 1 := by
    rw [show (∑ j, term j s t) = balancedCorrelation H i s.val i s.val from
      sum_thirdBalancedCorrelation_pair H hadamard i s.val i s.val t.val,
      balancedCorrelation_sameFirst H hadamard,Matrix.one_apply,ite_eq_left rfl]
  change (∑ j, ∑ s : S, ∑ t : S, term j s t) = _
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : S, ∑ _ : S, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun t _ => line s t)
    _ = _ := by simp [pow_two]

/-- The normalized class candidate in the original complex
column coordinates. -/
def balancedClassMean (H : Matrix I I ℂ) (S : Finset I) : Matrix I I ℂ :=
  ((S.card : ℂ)⁻¹)^2 • balancedClassCorrelation H S

private def realMean (H : Matrix I I ℂ) (S : Finset I) : Matrix I I ℝ :=
  ((S.card : ℝ)⁻¹)^2 • Matrix.of (fun i j => ∑ s : S, ∑ t : S, ‖balancedCorrelation H i s.val j t.val‖^2)

omit [DecidableEq I] in
private theorem realMean_embed (H : Matrix I I ℂ) (S : Finset I) :
    (realMean H S).map Complex.ofRealHom = balancedClassMean H S := by
  ext i j
  change ((realMean H S i j : ℝ) : ℂ) = balancedClassMean H S i j
  simp only [realMean,balancedClassMean,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_sum,balancedClassCorrelation]
  apply congrArg (((S.card : ℂ)⁻¹)^2 * ·)
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  exact (Complex.mul_conj' _).symm

private theorem realMean_stochastic (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I)
    (nonempty : S.Nonempty) : realMean H S ∈ doublyStochastic ℝ I := by
  have bLive : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne'
  have entry (i j : I) : ((realMean H S i j : ℝ) : ℂ) = balancedClassMean H S i j :=
    congrArg (fun A : Matrix I I ℂ => A i j) (realMean_embed H S)
  refine mem_doublyStochastic_iff_sum.mpr ⟨?_,?_,?_⟩
  · intro i j
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro i
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,entry,Complex.ofReal_one,balancedClassMean,Matrix.smul_apply,smul_eq_mul,
      ← Finset.mul_sum,balancedClassCorrelation_rowSum H hadamard,← mul_pow,inv_mul_cancel₀ bLive,one_pow]
  · intro j
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,entry,Complex.ofReal_one,balancedClassMean,Matrix.smul_apply,smul_eq_mul,
      ← Finset.mul_sum]
    rw [show (∑ i, balancedClassCorrelation H S i j) = (S.card : ℂ)^2 from
      (Finset.sum_congr rfl (fun i _ => balancedClassCorrelation_symm H S i j)).trans
        (balancedClassCorrelation_rowSum H hadamard S j)]
    rw [← mul_pow,inv_mul_cancel₀ bLive,one_pow]

private theorem complex_norm_le_one_of_stochastic {M : Matrix I I ℝ} (stochastic : M ∈ doublyStochastic ℝ I) :
    ‖M.map Complex.ofRealHom‖ ≤ 1 := by
  obtain ⟨w,nonnegative,total,read⟩ := exists_eq_sum_perm_of_mem_doublyStochastic stochastic
  let F : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℂ := Complex.ofRealCLM.toLinearMap.mapMatrix
  have permutation (σ : Equiv.Perm I) : F (σ.permMatrix ℝ) = σ.permMatrix ℂ := by
    ext i j
    by_cases hit : σ i = j <;> simp [F,PEquiv.toMatrix,hit]
  change ‖F M‖ ≤ 1
  rw [← read,map_sum]
  simp_rw [map_smul,permutation]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_of_nonneg (nonnegative _)]
  calc
    _ ≤ ∑ σ, w σ * 1 := Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (Matrix.permMatrix_l2_opNorm_le σ) (nonnegative σ)
    _ = 1 := by simp only [mul_one,total]

/-- The complex operator obtained from the real stochastic
class array is a contraction. -/
theorem balancedClassMean_norm_le_one (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (nonempty : S.Nonempty) : ‖balancedClassMean H S‖ ≤ 1 :=
  (realMean_embed H S) ▸ complex_norm_le_one_of_stochastic (realMean_stochastic H hadamard S nonempty)

/-- A balanced class mean that is a projection averages
exactly over classes of the size of the mask. -/
theorem balancedClassMean_uniformClasses (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (nonempty : S.Nonempty)
    (idempotent : balancedClassMean H S * balancedClassMean H S = balancedClassMean H S) :
    ∃ classes : Setoid I,
      (∀ i, (SymPlGH.Core.matrixAverageClass classes i).card = S.card) ∧
      ∀ i j, balancedClassMean H S i j = if classes.r i j then (S.card : ℂ)⁻¹ else 0 := by
  let M := realMean H S
  let P := balancedClassMean H S
  have embed : M.map Complex.ofRealHom = P := realMean_embed H S
  have nPos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have diag (i : I) : M i i = (S.card : ℝ)⁻¹ := by
    apply Complex.ofReal_injective
    change (M.map Complex.ofRealHom) i i = _
    rw [embed]
    simp only [P,balancedClassMean,Matrix.smul_apply,smul_eq_mul,
      balancedClassCorrelation_diag H hadamard,Complex.ofReal_inv,Complex.ofReal_natCast,pow_two,mul_assoc]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne'),mul_one]
  have symmetric : Mᵀ = M := by
    ext i j
    apply Complex.ofReal_injective
    change (M.map Complex.ofRealHom) j i = (M.map Complex.ofRealHom) i j
    rw [embed]
    simp only [P,balancedClassMean,Matrix.smul_apply,smul_eq_mul,balancedClassCorrelation_symm H S j i]
  have pIdem : M * M = M := by
    apply Matrix.map_injective Complex.ofReal_injective
    change (M * M).map Complex.ofRealHom = M.map Complex.ofRealHom
    rw [Matrix.map_mul,embed,idempotent]
  have gramIdem : (Mᵀ * M) * (Mᵀ * M) = Mᵀ * M := by
    rw [symmetric,pIdem,pIdem]
  obtain ⟨_,classes,_,read⟩ := SymPlGH.Core.exists_classAverage_of_stochastic_gram_idempotent M
    (realMean_stochastic H hadamard S nonempty)
    (fun i => diag i ▸ inv_pos.mpr nPos) gramIdem
  have size (i : I) : (SymPlGH.Core.matrixAverageClass classes i).card = S.card := by
    have v := diag i
    rw [read] at v
    change (if classes.r i i then ((SymPlGH.Core.matrixAverageClass classes i).card : ℝ)⁻¹ else 0) = _ at v
    rw [ite_eq_left (classes.refl i)] at v
    exact_mod_cast inv_injective v
  refine ⟨classes,size,fun i j => ?_⟩
  change P i j = _
  rw [← embed,read]
  change ((if classes.r i j then ((SymPlGH.Core.matrixAverageClass classes i).card : ℝ)⁻¹ else 0 : ℝ) : ℂ) = _
  rw [size]
  by_cases fit : classes.r i j <;> simp [fit]

end SymPlGH.TwoSorted
