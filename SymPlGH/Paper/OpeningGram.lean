module

public import SymPlGH.Problem.Binary.BinaryFiniteType
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Proportional or orthogonal: torsion Gram matrices

Let `v_1, …, v_n` be vectors of a complex inner product space whose Gram
matrix `G(i, j) = ⟪v_i, v_j⟫` has constant diagonal `γ`.

* If `G` is torsion (the quotient of any two nonzero entries is a root of
  unity), any two of the `v_i` are proportional or orthogonal
  (`gram_proportional_or_orthogonal`). A nonzero entry is `γ` times a root
  of unity, so `|⟪v_i, v_j⟫| = ‖v_i‖ ‖v_j‖`, and equality in the
  Cauchy–Schwarz inequality makes `v_i, v_j` proportional.
* If `G * G` is torsion as well, the classes of proportional vectors have
  one size `u` (`gram_card_class_eq`), `G * G = γ u G`
  (`gram_mul_self_eq_smul`), and `G` is a multiple of a projection
  (`gram_eq_smul_projection`). The diagonal entry of `G * G` at `i` is `γ²`
  times the size of the class of `v_i`; these are positive numbers whose
  quotients are roots of unity, so they are equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OpeningGram

open Matrix SymPlGH
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n : Type*} [Fintype n]

/-- A positive real number of finite order in `ℂ` is one. -/
theorem eq_one_of_isOfFinOrder_ofReal {a : ℝ} (ha : 0 ≤ a) (h : IsOfFinOrder (a : ℂ)) : a = 1 := by
  obtain ⟨k, hk, hz⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have e : a ^ k = 1 := by exact_mod_cast hz
  exact (pow_eq_one_iff_of_nonneg ha hk.ne').mp e

section Gram

variable (v : n → E)

omit [Fintype n] in
/-- The diagonal of the Gram matrix is the square norm. -/
theorem gram_diag (i : n) : gram ℂ v i i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [gram_apply, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

variable {v}

omit [Fintype n] in
/-- Under constant diagonal all vectors have the same norm. -/
theorem norm_eq_of_diag (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j) (i j : n) :
    ‖v i‖ = ‖v j‖ := by
  have h := diag i j
  rw [gram_diag, gram_diag] at h
  have h' : ‖v i‖ ^ 2 = ‖v j‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

omit [Fintype n] in
/-- Under constant diagonal and torsion, a nonzero entry has absolute value
the common square norm. -/
theorem norm_inner_eq_of_torsion (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2)) {i j : n}
    (hij : ⟪v i, v j⟫_ℂ ≠ 0) : ‖⟪v i, v j⟫_ℂ‖ = ‖v i‖ * ‖v j‖ := by
  have hi : v i ≠ 0 := fun h => hij (by rw [h, inner_zero_left])
  have hii : gram ℂ v i i ≠ 0 := by
    rw [gram_apply]
    exact inner_self_ne_zero.mpr hi
  have ht := tors (i, j) (i, i) hij hii
  have hn := IsOfFinOrder.norm_eq_one ht
  simp only [gram_apply, norm_div] at hn
  rw [div_eq_one_iff_eq (by simpa using hi)] at hn
  rw [hn, ← norm_eq_of_diag diag i j, inner_self_eq_norm_sq_to_K]
  simp [sq]

omit [Fintype n] in
/-- **Proportional or orthogonal.** If the Gram matrix of `v_1, …, v_n` has
constant diagonal and is torsion, any two of the `v_i` are proportional or
orthogonal. -/
theorem gram_proportional_or_orthogonal (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2)) (i j : n) :
    (∃ c : ℂ, c ≠ 0 ∧ v j = c • v i) ∨ ⟪v i, v j⟫_ℂ = 0 := by
  by_cases hij : ⟪v i, v j⟫_ℂ = 0
  · exact Or.inr hij
  · left
    have hi : v i ≠ 0 := fun h => hij (by rw [h, inner_zero_left])
    have hj : v j ≠ 0 := fun h => hij (by rw [h, inner_zero_right])
    exact (norm_inner_eq_norm_iff hi hj).mp (norm_inner_eq_of_torsion diag tors hij)

/-- The class of the vector `v_i`: the indices of the vectors proportional to it. -/
def propClass (v : n → E) (i : n) : Finset n := by
  classical exact Finset.univ.filter fun k => ∃ c : ℂ, v k = c • v i

/-- With nonzero vectors, `v_k` is proportional to `v_i` exactly when
`⟪v_i, v_k⟫ ≠ 0`. -/
theorem mem_propClass_iff (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2)) (hv : ∀ i, v i ≠ 0)
    (i k : n) : k ∈ propClass v i ↔ ⟪v i, v k⟫_ℂ ≠ 0 := by
  classical
  simp only [propClass, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hv k (by rw [hc, zero_smul])
    rw [hc, inner_smul_right]
    exact mul_ne_zero hc0 (inner_self_ne_zero.mpr (hv i))
  · intro h
    rcases gram_proportional_or_orthogonal diag tors i k with ⟨c, -, hc⟩ | h0
    · exact ⟨c, hc⟩
    · exact absurd h0 h

omit [Fintype n] in
/-- For `v_k` proportional to `v_i` with the same norm,
`⟪v_i, v_k⟫ ⟪v_k, v_j⟫ = ‖v_i‖² ⟪v_i, v_j⟫`. -/
theorem inner_mul_inner_of_prop {i j k : n} {c : ℂ} (hc : v k = c • v i)
    (hnorm : ‖v k‖ = ‖v i‖) :
    ⟪v i, v k⟫_ℂ * ⟪v k, v j⟫_ℂ = ((‖v i‖ ^ 2 : ℝ) : ℂ) * ⟪v i, v j⟫_ℂ := by
  by_cases hi : v i = 0
  · simp [hi]
  have hc1 : ‖c‖ = 1 := by
    rw [hc, norm_smul] at hnorm
    have hpos : 0 < ‖v i‖ := norm_pos_iff.mpr hi
    nlinarith [hnorm]
  have hcc : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    norm_num
  rw [hc, inner_smul_right, inner_smul_left,
    show ⟪v i, v i⟫_ℂ = ((‖v i‖ ^ 2 : ℝ) : ℂ) from gram_diag v i]
  linear_combination (((‖v i‖ ^ 2 : ℝ) : ℂ) * ⟪v i, v j⟫_ℂ) * hcc

variable [DecidableEq n]

/-- **The square of a torsion Gram matrix**: with constant diagonal and
torsion, `(G * G)(i, j) = |class of v_i| · ‖v_i‖² · G(i, j)`. -/
theorem gram_mul_self_apply (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2)) (hv : ∀ i, v i ≠ 0)
    (i j : n) :
    (gram ℂ v * gram ℂ v) i j =
      ((propClass v i).card : ℂ) * ((‖v i‖ ^ 2 : ℝ) : ℂ) * gram ℂ v i j := by
  classical
  rw [Matrix.mul_apply]
  have term : ∀ k, gram ℂ v i k * gram ℂ v k j =
      if k ∈ propClass v i then ((‖v i‖ ^ 2 : ℝ) : ℂ) * gram ℂ v i j else 0 := by
    intro k
    simp only [gram_apply]
    by_cases hk : k ∈ propClass v i
    · rw [ite_eq_left hk]
      have hk' := hk
      simp only [propClass, Finset.mem_filter, Finset.mem_univ, true_and] at hk'
      obtain ⟨c, hc⟩ := hk'
      exact inner_mul_inner_of_prop hc (norm_eq_of_diag diag k i)
    · rw [ite_eq_right hk]
      have h0 : ⟪v i, v k⟫_ℂ = 0 := by
        by_contra h
        exact hk ((mem_propClass_iff diag tors hv i k).mpr h)
      rw [h0, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => term k, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **One size of class.** If the Gram matrix and its square are torsion, with
constant diagonal, the classes of proportional vectors have one size. -/
theorem gram_card_class_eq (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2))
    (tors2 : HasTorsionRatios (fun p : n × n => (gram ℂ v * gram ℂ v) p.1 p.2)) (i j : n) :
    (propClass v i).card = (propClass v j).card := by
  classical
  by_cases hv : ∀ k, v k ≠ 0
  · have hpos : ∀ k, 0 < (propClass v k).card := fun k =>
      Finset.card_pos.mpr ⟨k, by
        simp only [propClass, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨1, (one_smul ℂ (v k)).symm⟩⟩
    have hd : ∀ k, (gram ℂ v * gram ℂ v) k k =
        (((propClass v k).card * (‖v i‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [gram_mul_self_apply diag tors hv, gram_diag, norm_eq_of_diag diag k i]
      push_cast
      ring
    have hni : 0 < ‖v i‖ := norm_pos_iff.mpr (hv i)
    have hne : ∀ k, (gram ℂ v * gram ℂ v) k k ≠ 0 := by
      intro k
      rw [hd]
      exact_mod_cast (mul_pos (by exact_mod_cast hpos k) (by positivity)).ne'
    have ht := tors2 (i, i) (j, j) (hne i) (hne j)
    simp only [hd] at ht
    rw [← Complex.ofReal_div] at ht
    have h1 := eq_one_of_isOfFinOrder_ofReal (by positivity) ht
    have hj0 : ((propClass v j).card : ℝ) * (‖v i‖ ^ 2) ^ 2 ≠ 0 :=
      (mul_pos (by exact_mod_cast hpos j) (by positivity)).ne'
    rw [div_eq_one_iff_eq hj0] at h1
    have := mul_right_cancel₀ (by positivity : ((‖v i‖ ^ 2) ^ 2 : ℝ) ≠ 0) h1
    exact_mod_cast this
  · push Not at hv
    obtain ⟨k0, hk0⟩ := hv
    have hz : ∀ k, v k = 0 := by
      intro k
      have := norm_eq_of_diag diag k k0
      rw [hk0, norm_zero] at this
      exact norm_eq_zero.mp this
    have hall : ∀ m, propClass v m = Finset.univ := by
      intro m
      ext k
      simp only [propClass, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨0, by rw [hz k, zero_smul]⟩
    rw [hall, hall]

/-- **The square is a multiple of the Gram matrix.** If the Gram matrix and its
square are torsion, with constant diagonal `γ`, then `G * G = γ u G` where `u`
is the common size of the classes of proportional vectors. -/
theorem gram_mul_self_eq_smul (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2))
    (tors2 : HasTorsionRatios (fun p : n × n => (gram ℂ v * gram ℂ v) p.1 p.2)) (i₀ : n) :
    gram ℂ v * gram ℂ v =
      ((((propClass v i₀).card : ℝ) * ‖v i₀‖ ^ 2 : ℝ) : ℂ) • gram ℂ v := by
  by_cases hv : ∀ k, v k ≠ 0
  · ext i j
    rw [gram_mul_self_apply diag tors hv, gram_card_class_eq diag tors tors2 i i₀,
      norm_eq_of_diag diag i i₀, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · push Not at hv
    obtain ⟨k0, hk0⟩ := hv
    have hz : v = 0 := by
      funext k
      have := norm_eq_of_diag diag k k0
      rw [hk0, norm_zero] at this
      exact norm_eq_zero.mp this
    subst hz
    simp

/-- **A multiple of a projection.** If the Gram matrix of `v_1, …, v_n` has
constant diagonal, and it and its square are torsion, then it is a
nonnegative multiple of a Hermitian projection. -/
theorem gram_eq_smul_projection (diag : ∀ i j, gram ℂ v i i = gram ℂ v j j)
    (tors : HasTorsionRatios (fun p : n × n => gram ℂ v p.1 p.2))
    (tors2 : HasTorsionRatios (fun p : n × n => (gram ℂ v * gram ℂ v) p.1 p.2)) :
    ∃ (s : ℝ) (P : Matrix n n ℂ), 0 ≤ s ∧ P.IsHermitian ∧ P * P = P ∧ gram ℂ v = (s : ℂ) • P := by
  by_cases hn : IsEmpty n
  · exact ⟨0, 0, le_rfl, isHermitian_zero, by simp, Subsingleton.elim _ _⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hn
  set s : ℝ := ((propClass v i₀).card : ℝ) * ‖v i₀‖ ^ 2 with hs
  have hsq := gram_mul_self_eq_smul diag tors tors2 i₀
  rw [← hs] at hsq
  by_cases hs0 : s = 0
  · refine ⟨0, 0, le_rfl, isHermitian_zero, by simp, ?_⟩
    have hcard : 0 < (propClass v i₀).card := Finset.card_pos.mpr ⟨i₀, by
      classical
      simp only [propClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, (one_smul ℂ (v i₀)).symm⟩⟩
    have hnorm : ‖v i₀‖ = 0 := by
      rw [hs] at hs0
      have : ‖v i₀‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hs0 with h | h
        · exact absurd h (by exact_mod_cast hcard.ne')
        · exact h
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have hz : ∀ k, v k = 0 := fun k => by
      have := norm_eq_of_diag diag k i₀
      rw [hnorm] at this
      exact norm_eq_zero.mp this
    have : v = 0 := funext hz
    subst this
    simp
  · refine ⟨s, (s⁻¹ : ℂ) • gram ℂ v, by positivity, ?_, ?_, ?_⟩
    · have hH := isHermitian_gram ℂ v
      unfold Matrix.IsHermitian at hH ⊢
      rw [Matrix.conjTranspose_smul, hH, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    · have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
      rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
      congr 1
      field_simp
    · have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
      rw [smul_smul, mul_inv_cancel₀ hsc, one_smul]

end Gram

end SymPlGH.Paper.OpeningGram
