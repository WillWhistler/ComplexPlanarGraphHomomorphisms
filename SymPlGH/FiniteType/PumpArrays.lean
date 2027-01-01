module

public import SymPlGH.FiniteType.Rays
public import SymPlGH.Problem.Binary.BinaryFiniteType
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The two positive semidefinite tests of Lemma 26.4 on arrays

Lemma 26.4, in a bounded-power form: two positive semidefinite
matrices and the first `q` entrywise powers for a `q`-colour test.

* `isPump`: an entrywise nonnegative positive semidefinite real matrix
  with two distinct positive eigenvalues.
* `exists_uniform_of_noPump`: the `B` half. Torsion ratios of the row
  sums, column sums and squared row norms of a nonnegative array, and
  absence of a pump in its row Gram, make all positive entries equal.
* `gram_div_isOfFinOrder_of_noPump`: the `D` half, for a Gram matrix
  `D(x,y) = ⟨v_x, v_y⟩` whose positive diagonal entries share one value
  `β`. If the entrywise squared modulus of `D` is no pump and the row
  sums of `D^{∘k}` have torsion ratios for `1 ≤ k ≤ q`, every nonzero
  entry of `D` is `β` times a root of unity.

The `D` half replaces the rank-one block argument of the text by a row
mass computation: for the scaled idempotent `P = D∘D̄` with `P² = sP`,
the row sums `r` satisfy `∑ r_i² = s ∑ r_i` and `r_i ≥ s` on live rows,
so every live row sum is `s`, and
`zero_or_active_diagonal_of_scaled_idempotent` applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.FiniteType

open SymPlGH
open scoped ComplexConjugate BigOperators Matrix

section Torsion

/-- Ratios of two torsion elements of `ℂ` are torsion. -/
theorem isOfFinOrder_div_of_complex {x y : ℂ} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y) :
    IsOfFinOrder (x / y) := by
  obtain ⟨n, hn, hxn⟩ := hx.exists_pow_eq_one
  obtain ⟨k, hk, hyk⟩ := hy.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [div_pow, pow_mul, hxn, one_pow, mul_comm, pow_mul, hyk, one_pow, div_one]

/-- Torsion ratios of a real unary read in `ℂ` are torsion ratios in `ℝ`. -/
theorem hasTorsionRatios_real_of_complex {I : Type*} (f : I → ℝ)
    (h : HasTorsionRatios (fun i => (f i : ℂ))) :
    ∀ i j, f i ≠ 0 → f j ≠ 0 → IsOfFinOrder (f i / f j) := by
  intro i j hi hj
  obtain ⟨n, hn, hp⟩ :=
    (h i j (Complex.ofReal_ne_zero.mpr hi) (Complex.ofReal_ne_zero.mpr hj)).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  apply Complex.ofReal_injective
  push_cast
  exact hp

end Torsion

section PowerSums

open Polynomial in
/-- **Vandermonde step of S4.6.** A complex array with a nonzero entry
has a nonzero power sum `∑ f^k` for some `1 ≤ k ≤ card ι`. The
polynomial `X ∏ (X - z)` over the other nonzero values vanishes at
every value but one, has no constant term and degree at most `card ι`. -/
theorem exists_powerSum_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℂ) (hf : ∃ i, f i ≠ 0) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card ι ∧ ∑ i, f i ^ k ≠ 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hf
  let Z : Finset ℂ := (Finset.univ.image f).erase 0
  let z1 : ℂ := f i0
  have hz1Z : z1 ∈ Z := Finset.mem_erase.mpr ⟨hi0, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let p : ℂ[X] := X * ∏ z ∈ Z.erase z1, (X - C z)
  have hdeg : p.natDegree < Fintype.card ι + 1 := by
    have h1 : p.natDegree ≤ 1 + (Z.erase z1).card := by
      refine natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le ?_)
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      calc ∑ z ∈ Z.erase z1, (X - C z).natDegree ≤ ∑ _z ∈ Z.erase z1, 1 :=
            Finset.sum_le_sum (f := fun z => (X - C z : ℂ[X]).natDegree) fun z _ => natDegree_X_sub_C_le z
        _ = (Z.erase z1).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (Z.erase z1).card + 1 = Z.card := Finset.card_erase_add_one hz1Z
    have h3 : Z.card ≤ Fintype.card ι :=
      (Finset.card_erase_le).trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
    omega
  by_contra hall
  push Not at hall
  have hsum0 : ∑ i, p.eval (f i) = 0 := by
    simp only [eval_eq_sum_range' hdeg]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, coeff_X_mul_zero, zero_mul]
    · rw [hall k hpos (by have := Finset.mem_range.mp hk; omega), mul_zero]
  have hval : ∀ i, p.eval (f i) = if f i = z1 then p.eval z1 else 0 := by
    intro i
    split_ifs with h
    · rw [h]
    · simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
      by_cases h0 : f i = 0
      · rw [h0, zero_mul]
      · apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (i := f i)
        · exact Finset.mem_erase.mpr ⟨h, Finset.mem_erase.mpr
            ⟨h0, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩⟩
        · exact sub_self _
  have hz1 : p.eval z1 ≠ 0 := by
    simp only [p, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    refine mul_ne_zero hi0 (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
  rw [Finset.sum_congr rfl fun i _ => hval i, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const] at hsum0
  have hcard : (Finset.univ.filter fun i => f i = z1).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [nsmul_eq_mul] at hsum0
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard) hz1 hsum0

end PowerSums

section CauchySchwarz

variable {ι : Type*} [Fintype ι]

/-- The complex inner product, linear in the first array. -/
def cdot (f g : ι → ℂ) : ℂ := ∑ p, f p * conj (g p)

/-- The pairing of a vector with itself is its squared norm. -/
theorem cdot_self (f : ι → ℂ) : cdot f f = (sqNorm f : ℂ) := by
  simp only [cdot, sqNorm, Complex.mul_conj, Complex.ofReal_sum]

/-- Swapping the pairing conjugates it. -/
theorem cdot_swap (f g : ι → ℂ) : cdot g f = conj (cdot f g) := by
  simp only [cdot, map_sum, map_mul, Complex.conj_conj, mul_comm]

/-- The Cauchy–Schwarz identity:
`∑ |f ‖g‖² - ⟨f,g⟩ g|² = ‖g‖² (‖f‖²‖g‖² - |⟨f,g⟩|²)`. -/
theorem sum_normSq_sub_cdot (f g : ι → ℂ) :
    ∑ p, Complex.normSq (f p * (sqNorm g : ℂ) - cdot f g * g p) =
      sqNorm g * (sqNorm f * sqNorm g - Complex.normSq (cdot f g)) := by
  apply Complex.ofReal_injective
  set N : ℂ := (sqNorm g : ℂ) with hN
  set G : ℂ := cdot f g with hG
  have hNc : conj N = N := Complex.conj_ofReal _
  have hff : ∑ p, f p * conj (f p) = (sqNorm f : ℂ) := cdot_self f
  have hgg : ∑ p, g p * conj (g p) = N := cdot_self g
  have hgf : ∑ p, g p * conj (f p) = conj G := cdot_swap f g
  have hfg : ∑ p, f p * conj (g p) = G := rfl
  have hpt : ∀ p, (Complex.normSq (f p * N - G * g p) : ℂ) =
      N * N * (f p * conj (f p)) - N * conj G * (f p * conj (g p)) -
        N * G * (g p * conj (f p)) + G * conj G * (g p * conj (g p)) := by
    intro p
    rw [← Complex.mul_conj]
    simp only [map_sub, map_mul, hNc]
    ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun p _ => hpt p]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hff, hgg, hgf, hfg]
  have hG2 : (Complex.normSq G : ℂ) = G * conj G := (Complex.mul_conj G).symm
  push_cast
  rw [hG2, ← hN]
  ring

/-- Cauchy–Schwarz. -/
theorem normSq_cdot_le (f g : ι → ℂ) :
    Complex.normSq (cdot f g) ≤ sqNorm f * sqNorm g := by
  rcases (sqNorm_nonneg g).eq_or_lt with h0 | hpos
  · have hg : g = 0 := (sqNorm_eq_zero_iff g).mp h0.symm
    simp [hg, cdot, sqNorm]
  · have h := sum_normSq_sub_cdot f g
    have hnn : 0 ≤ ∑ p, Complex.normSq (f p * (sqNorm g : ℂ) - cdot f g * g p) :=
      Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _
    rw [h] at hnn
    nlinarith

/-- Equality in Cauchy–Schwarz makes `f` proportional to `g`. -/
theorem eq_smul_of_normSq_cdot_eq (f g : ι → ℂ) (hg : sqNorm g ≠ 0)
    (heq : Complex.normSq (cdot f g) = sqNorm f * sqNorm g) :
    ∀ p, f p = cdot f g / (sqNorm g : ℂ) * g p := by
  have h := sum_normSq_sub_cdot f g
  rw [heq, sub_self, mul_zero] at h
  intro p
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Complex.normSq_nonneg _).mp h p
    (Finset.mem_univ p)
  have hp' := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hp)
  have hgc : (sqNorm g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  field_simp
  linear_combination hp'

end CauchySchwarz

section Pump

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- An **actual pump** in array form (Theorem 26.7): an
entrywise nonnegative positive semidefinite real matrix with two
distinct positive eigenvalues. -/
def IsPump (P : Matrix C C ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∃ h : P.PosSemidef, ∃ i j, 0 < h.isHermitian.eigenvalues i ∧
    0 < h.isHermitian.eigenvalues j ∧ h.isHermitian.eigenvalues i ≠ h.isHermitian.eigenvalues j

/-- Without a pump all positive eigenvalues are equal. -/
theorem eigenvalues_eq_of_not_isPump (P : Matrix C C ℝ) (nn : ∀ i j, 0 ≤ P i j)
    (psd : P.PosSemidef) (h : ¬ IsPump P) :
    ∀ i j, 0 < psd.isHermitian.eigenvalues i → 0 < psd.isHermitian.eigenvalues j →
      psd.isHermitian.eigenvalues i = psd.isHermitian.eigenvalues j := by
  intro i j hi hj
  by_contra hne
  exact h ⟨nn, psd, i, j, hi, hj, hne⟩

/-- No pump in a nonnegative positive semidefinite matrix makes it a
scaled idempotent. -/
theorem exists_sq_eq_smul_of_not_isPump (P : Matrix C C ℝ) (nn : ∀ i j, 0 ≤ P i j)
    (psd : P.PosSemidef) (h : ¬ IsPump P) : ∃ s : ℝ, P * P = s • P := by
  have flat := eigenvalues_eq_of_not_isPump P nn psd h
  have existsScale : ∃ s : ℝ, ∀ i, psd.isHermitian.eigenvalues i = 0 ∨
      psd.isHermitian.eigenvalues i = s := by
    by_cases pos : ∃ i, 0 < psd.isHermitian.eigenvalues i
    · obtain ⟨j, hj⟩ := pos
      refine ⟨psd.isHermitian.eigenvalues j, fun i => ?_⟩
      rcases (psd.eigenvalues_nonneg i).eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (flat i j h hj)
    · push Not at pos
      exact ⟨0, fun i => Or.inl (le_antisymm (pos i) (psd.eigenvalues_nonneg i))⟩
  obtain ⟨s, hs⟩ := existsScale
  exact ⟨s, TwoSorted.square_eq_smul_of_eigenvalues_eq_zero_or P psd.isHermitian s hs⟩

/-- **The `B` half of S4.6.** A nonnegative array whose row sums,
column sums and squared row norms have torsion ratios, and whose row
Gram `MMᵗ` is no pump, has all positive entries equal. -/
theorem exists_uniform_of_noPump {Y : Type*} [Fintype Y] (M : Matrix C Y ℝ)
    (nn : ∀ i j, 0 ≤ M i j)
    (rows : ∀ i j, (∑ y, M i y) ≠ 0 → (∑ y, M j y) ≠ 0 →
      IsOfFinOrder ((∑ y, M i y) / ∑ y, M j y))
    (cols : ∀ i j, (∑ x, M x i) ≠ 0 → (∑ x, M x j) ≠ 0 →
      IsOfFinOrder ((∑ x, M x i) / ∑ x, M x j))
    (sqRows : ∀ i j, (∑ y, M i y ^ 2) ≠ 0 → (∑ y, M j y ^ 2) ≠ 0 →
      IsOfFinOrder ((∑ y, M i y ^ 2) / ∑ y, M j y ^ 2))
    (noPump : ¬ IsPump (M * Mᵀ)) :
    ∃ β > 0, ∀ i j, M i j = 0 ∨ M i j = β := by
  obtain ⟨r, rpos, rowMass⟩ := exists_positive_mass_of_torsionRatios
    (fun i => ∑ j, M i j) (fun i => Finset.sum_nonneg fun j _ => nn i j) rows
  obtain ⟨c, cpos, colMass⟩ := exists_positive_mass_of_torsionRatios
    (fun j => ∑ i, M i j) (fun j => Finset.sum_nonneg fun i _ => nn i j) cols
  obtain ⟨d, dpos, diagMass⟩ := exists_positive_mass_of_torsionRatios
    (fun i => ∑ j, M i j ^ 2) (fun i => Finset.sum_nonneg fun j _ => sq_nonneg (M i j)) sqRows
  have diagonal (i : C) (h : (∑ j, M i j) ≠ 0) : (M * Mᵀ) i i = d := by
    have nonzero : (∑ j, M i j ^ 2) ≠ 0 := by
      intro hz
      apply h
      have parts := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (M i j)).mp hz
      apply Finset.sum_eq_zero
      intro j hj
      have hpart := parts j hj
      nlinarith
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] using
      (diagMass i).resolve_left nonzero
  have psd : (M * Mᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have gnn : ∀ i j, 0 ≤ (M * Mᵀ) i j := fun i j =>
    Finset.sum_nonneg fun a _ => mul_nonneg (nn i a) (nn j a)
  have gramRange := rowGram_zero_or_active_diagonal_of_flat M nn r c d rpos cpos dpos
    rowMass colMass diagonal psd (eigenvalues_eq_of_not_isPump _ gnn psd noPump)
  refine ⟨d / r, div_pos dpos rpos, fun i j => ?_⟩
  rcases (nn i j).eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr (positive_entry_eq_and_support_card_of_flat_mass M nn r c d rpos dpos
      rowMass colMass diagonal gramRange h).1

end Pump

section Gram

variable {C : Type*} {ι : Type*} [Fintype ι]

/-- The Gram matrix of a family of complex arrays. -/
def gram (v : C → ι → ℂ) : Matrix C C ℂ :=
  Matrix.of fun x y => cdot (v x) (v y)

/-- The entrywise squared modulus `D ∘ D̄` of a Gram matrix, as a real matrix. -/
def schur (v : C → ι → ℂ) : Matrix C C ℝ :=
  Matrix.of fun x y => Complex.normSq (gram v x y)

/-- Real Gram factor of `D ∘ D̄`: real and imaginary parts of the
arrays `v_x ⊗ v̄_x`. -/
def schurFactor (v : C → ι → ℂ) : Matrix C (ι × ι × Bool) ℝ :=
  Matrix.of fun x t => if t.2.2 then (v x t.1 * conj (v x t.2.1)).re
    else (v x t.1 * conj (v x t.2.1)).im

/-- The Schur matrix factors as `F Fᵀ`. -/
theorem schur_eq_factor (v : C → ι → ℂ) :
    schur v = schurFactor v * (schurFactor v)ᵀ := by
  ext x y
  simp only [schur, gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    schurFactor, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  have key : (Complex.normSq (cdot (v x) (v y)) : ℂ) =
      ∑ p, ∑ q, (v x p * conj (v x q)) * conj (v y p * conj (v y q)) := by
    rw [← Complex.mul_conj, cdot, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [map_mul, Complex.conj_conj]
    ring
  have hre := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The Schur product array is positive semidefinite. -/
theorem schur_posSemidef [Fintype C] (v : C → ι → ℂ) : (schur v).PosSemidef := by
  rw [schur_eq_factor, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The diagonal Gram entries are the squared norms. -/
theorem gram_self (v : C → ι → ℂ) (x : C) : gram v x x = (sqNorm (v x) : ℂ) := cdot_self _

/-- The Gram matrix is Hermitian. -/
theorem gram_swap (v : C → ι → ℂ) (x y : C) : gram v y x = conj (gram v x y) := cdot_swap _ _

/-- Gram entries at dead vectors vanish. -/
theorem gram_eq_zero_of_dead (v : C → ι → ℂ) {x : C} (hx : sqNorm (v x) = 0) (y : C) :
    gram v x y = 0 := by
  have h : v x = 0 := (sqNorm_eq_zero_iff _).mp hx
  simp [gram, cdot, h]

end Gram

section DHalf

variable {C : Type*} [Fintype C] [DecidableEq C] {ι : Type*} [Fintype ι]

/-- **The `D` half of S4.6.** Let the positive diagonal entries of the
Gram matrix `D` share the value `β`, let `D ∘ D̄` be no pump, and let
the row sums of `D^{∘k}` have torsion ratios for `1 ≤ k ≤ card C`. Then
every nonzero entry of `D` is `β` times a root of unity. -/
theorem gram_div_isOfFinOrder_of_noPump (v : C → ι → ℂ) (β : ℝ) (hβ : 0 < β)
    (diag : ∀ x, sqNorm (v x) = 0 ∨ sqNorm (v x) = β)
    (noPump : ¬ IsPump (schur v))
    (powers : ∀ k, 0 < k → k ≤ Fintype.card C →
      HasTorsionRatios (fun x => ∑ y, gram v x y ^ k))
    {x y : C} (hxy : gram v x y ≠ 0) :
    IsOfFinOrder (gram v x y / β) := by
  classical
  let P := schur v
  have nn : ∀ i j, 0 ≤ P i j := fun i j => Complex.normSq_nonneg _
  have symmetric : ∀ i j, P i j = P j i := by
    intro i j
    simp only [P, schur, Matrix.of_apply, gram_swap v i j, Complex.normSq_conj]
  obtain ⟨s, hs⟩ := exists_sq_eq_smul_of_not_isPump P nn (schur_posSemidef v) noPump
  have hsq : ∀ i k, (∑ j, P i j * P j k) = s * P i k := by
    intro i k
    have := congrArg (fun H : Matrix C C ℝ => H i k) hs
    simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using this
  have dead : ∀ i, sqNorm (v i) = 0 → ∀ k, P i k = 0 := by
    intro i hi k
    simp only [P, schur, Matrix.of_apply, gram_eq_zero_of_dead v hi, map_zero]
  have liveDiag : ∀ i, sqNorm (v i) = β → P i i = β ^ 2 := by
    intro i hi
    simp only [P, schur, Matrix.of_apply, gram_self, hi, Complex.normSq_ofReal, pow_two]
  have bound : ∀ i j, P i j ≤ β ^ 2 := by
    intro i j
    have h := normSq_cdot_le (v i) (v j)
    have hi : sqNorm (v i) ≤ β := by rcases diag i with h | h <;> linarith [h ▸ hβ.le]
    have hj : sqNorm (v j) ≤ β := by rcases diag j with h | h <;> linarith [h ▸ hβ.le]
    calc P i j = Complex.normSq (cdot (v i) (v j)) := rfl
      _ ≤ sqNorm (v i) * sqNorm (v j) := h
      _ ≤ β * β := mul_le_mul hi hj (sqNorm_nonneg _) hβ.le
      _ = β ^ 2 := (pow_two β).symm
  -- live rows of `x`
  have hxlive : sqNorm (v x) = β := by
    rcases diag x with h | h
    · exact absurd (gram_eq_zero_of_dead v h y) hxy
    · exact h
  have hylive : sqNorm (v y) = β := by
    rcases diag y with h | h
    · exact absurd (by rw [gram_swap, gram_eq_zero_of_dead v h x, map_zero]) hxy
    · exact h
  -- the scale `s` is positive
  have hβ2 : 0 < β ^ 2 := pow_pos hβ 2
  have rowSq : ∀ i, sqNorm (v i) = β → s * β ^ 2 = ∑ k, P i k * P i k := by
    intro i hi
    rw [← liveDiag i hi, ← hsq i i]
    exact Finset.sum_congr rfl fun k _ => by rw [symmetric k i]
  have spos : 0 < s := by
    have h := rowSq x hxlive
    have hle : P x x * P x x ≤ ∑ k, P x k * P x k :=
      Finset.single_le_sum (f := fun k => P x k * P x k)
        (fun k _ => mul_nonneg (nn x k) (nn x k)) (Finset.mem_univ x)
    rw [liveDiag x hxlive] at hle
    nlinarith
  -- every live row sum equals `s`
  let r : C → ℝ := fun i => ∑ k, P i k
  have rnn : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun k _ => nn i k
  have rge : ∀ i, sqNorm (v i) = β → s ≤ r i := by
    intro i hi
    have h := rowSq i hi
    have hle : ∑ k, P i k * P i k ≤ ∑ k, β ^ 2 * P i k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (bound i k) (nn i k)
    rw [← Finset.mul_sum, ← h] at hle
    change s ≤ ∑ k, P i k
    nlinarith
  have total : ∑ i, r i * (r i - s) = 0 := by
    have h1 : ∑ i, r i * r i = ∑ j, ∑ k, ∑ i, P j i * P i k := by
      simp only [r, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
        rw [symmetric i j]
    have h2 : ∑ j, ∑ k, ∑ i, P j i * P i k = s * ∑ i, r i := by
      simp only [hsq, r, Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
    rw [Finset.mul_sum]
    simp only [mul_comm s, sub_self]
  have rowMass : ∀ i, r i = 0 ∨ r i = s := by
    intro i
    have hterm : ∀ j, 0 ≤ r j * (r j - s) := by
      intro j
      rcases diag j with h | h
      · have : r j = 0 := Finset.sum_eq_zero fun k _ => dead j h k
        rw [this, zero_mul]
      · exact mul_nonneg (rnn j) (sub_nonneg.mpr (rge j h))
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).mp total i
      (Finset.mem_univ i)
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have diagonal : ∀ i, r i ≠ 0 → P i i = β ^ 2 := by
    intro i hi
    rcases diag i with h | h
    · exact absurd (Finset.sum_eq_zero fun k _ => dead i h k) hi
    · exact liveDiag i h
  have range := zero_or_active_diagonal_of_scaled_idempotent P nn symmetric s (β ^ 2) s spos
    rowMass diagonal bound hs
  -- equality in Cauchy–Schwarz
  have hPxy : P x y = β ^ 2 := by
    rcases range x y with h | h
    · exact absurd (Complex.normSq_eq_zero.mp h) hxy
    · exact h
  let u : ℂ := gram v x y / β
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hu : u ≠ 0 := div_ne_zero hxy hβc
  have prop : ∀ p, v x p = u * v y p := by
    have h := eq_smul_of_normSq_cdot_eq (v x) (v y) (by rw [hylive]; exact hβ.ne')
      (by
        change P x y = _
        rw [hPxy, hxlive, hylive, pow_two])
    intro p
    rw [h p, hylive]
    rfl
  have row : ∀ z, gram v x z = u * gram v y z := by
    intro z
    simp only [gram, cdot, Matrix.of_apply, prop, Finset.mul_sum, mul_assoc]
  -- Vandermonde on the row of `y`
  obtain ⟨k, hk, hkq, hne⟩ := exists_powerSum_ne_zero (fun z => gram v y z)
    ⟨y, by rw [gram_self, hylive]; exact hβc⟩
  have hrowk : (∑ z, gram v x z ^ k) = u ^ k * ∑ z, gram v y z ^ k := by
    simp only [row, mul_pow, Finset.mul_sum]
  have hxne : (∑ z, gram v x z ^ k) ≠ 0 := by
    rw [hrowk]
    exact mul_ne_zero (pow_ne_zero _ hu) hne
  have htor := powers k hk hkq x y hxne hne
  dsimp only at htor
  rw [hrowk, mul_div_assoc, div_self hne, mul_one] at htor
  exact htor.of_pow hk.ne'

/-- All ratios of nonzero Gram entries are torsion under the
hypotheses of `gram_div_isOfFinOrder_of_noPump`. -/
theorem gram_ratio_isOfFinOrder_of_noPump (v : C → ι → ℂ) (β : ℝ) (hβ : 0 < β)
    (diag : ∀ x, sqNorm (v x) = 0 ∨ sqNorm (v x) = β)
    (noPump : ¬ IsPump (schur v))
    (powers : ∀ k, 0 < k → k ≤ Fintype.card C →
      HasTorsionRatios (fun x => ∑ y, gram v x y ^ k))
    {x y x' y' : C} (h : gram v x y ≠ 0) (h' : gram v x' y' ≠ 0) :
    IsOfFinOrder (gram v x y / gram v x' y') := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have e : gram v x y / gram v x' y' = (gram v x y / β) / (gram v x' y' / β) := by
    field_simp
  rw [e]
  exact isOfFinOrder_div_of_complex
    (gram_div_isOfFinOrder_of_noPump v β hβ diag noPump powers h)
    (gram_div_isOfFinOrder_of_noPump v β hβ diag noPump powers h')

end DHalf

end SymPlGH.FiniteType
