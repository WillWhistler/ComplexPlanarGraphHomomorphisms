module

public import SymPlGH.Hardness.Ordinary.Chart.CubeGram

/-!
# The four-cycle and four-cube tests

See Lemma 35.6. A graded symmetric
complex Hadamard matrix `G` of diagonal one on `F₂^e` whose Gram test
matrices `|(T^{∘k} ∘ G)(T^{∘k} ∘ G)^*|^{∘2}` have complete support
components for every `k` is `G(x, y) = ε(x) ε(y) i^{|x + y|}` with a sign `ε`
(`graded_cube_eq_ising`).

Route. Dephase `G` to `R` and let `A` be the degree-one coefficients
(`DephasedCube.coef`). If some `A_ll ≠ 1`, then:

* if the rows `l` and `c` are supported in `{l, c}` for some `c ≠ l` (the
  pair chunks and the exchanged one-coordinate blocks of Lemma 35.6), the
  leading edges `e_l ~ 0 ~ e_c` and the exact zero at `(e_l, e_c)` contradict
  the test (the four-cycle);
* otherwise `A_ll = 0` and row `l` has two entries `c, d`; a second row
  `l'` on `{c, d}` closes a chunk `{l, l', c, d}` (two exchanged pairs), the
  column lemma gives `f_{e_l + e_l'} = χ_c χ_d`, and the leading edges
  `e_c ~ 0 ~ e_l + e_l'` with the exact zero at `(e_c, e_l + e_l')`
  contradict the test (the four-cube).

So `A = I`, the column lemma gives `R(x, y) = (-1)^{x·y}`, and the diagonal
gives the signs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary Filter
open scoped BigOperators Matrix ComplexConjugate

variable {e : ℕ}

/-- Three nonzero complex numbers are not pairwise orthogonal in `ℝ²`. -/
theorem three_orth {z₁ z₂ z₃ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0)
    (h12 : z₁ * star z₂ + z₂ * star z₁ = 0) (h13 : z₁ * star z₃ + z₃ * star z₁ = 0)
    (h23 : z₂ * star z₃ + z₃ * star z₂ = 0) : False := by
  have re : ∀ z w : ℂ, z * star w + w * star z = 0 → z.re * w.re + z.im * w.im = 0 := by
    intro z w h
    have := congrArg Complex.re h
    simp [Complex.mul_re] at this
    linarith
  have p12 := re _ _ h12
  have p13 := re _ _ h13
  have p23 := re _ _ h23
  have n : ∀ z : ℂ, z ≠ 0 → 0 < z.re ^ 2 + z.im ^ 2 := by
    intro z hz
    have h := Complex.normSq_pos.mpr hz
    rw [Complex.normSq_apply] at h
    nlinarith
  have n1 := n _ h₁
  have n2 := n _ h₂
  have n3 := n _ h₃
  set a1 := z₁.re; set b1 := z₁.im; set a2 := z₂.re; set b2 := z₂.im
  set a3 := z₃.re; set b3 := z₃.im
  have e2 : (a1 * b2 - a2 * b1) ^ 2 = (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) := by
    linear_combination (-(a1 * a2 + b1 * b2)) * p12
  have e3 : (a1 * b3 - a3 * b1) ^ 2 = (a1 ^ 2 + b1 ^ 2) * (a3 ^ 2 + b3 ^ 2) := by
    linear_combination (-(a1 * a3 + b1 * b3)) * p13
  have key : (a1 * b2 - a2 * b1) * (a1 * b3 - a3 * b1) = 0 := by
    linear_combination (a1 ^ 2 + b1 ^ 2) * p23 - (a1 * a3 + b1 * b3) * p12
  rcases mul_eq_zero.mp key with h | h
  · rw [h] at e2; nlinarith [mul_pos n1 n2]
  · rw [h] at e3; nlinarith [mul_pos n1 n3]

namespace DephasedCube

variable {R : Matrix (Cube e) (Cube e) ℂ} (hR : DephasedCube R)
include hR

/-- Each row of the degree-one coefficient matrix has unit norm. -/
theorem row_normSq (l : Fin e) : ∑ k, Complex.normSq (hR.coef l k) = 1 := by
  have h := congrArg Complex.re (hR.row_orth l l)
  rw [ite_eq_left rfl, Complex.re_sum] at h
  simpa [Complex.mul_conj] using h

/-- Each column of the degree-one coefficient matrix has unit norm. -/
theorem col_normSq (c : Fin e) : ∑ k, Complex.normSq (hR.coef k c) = 1 := by
  have h := congrArg Complex.re (hR.col_orth c c)
  rw [ite_eq_left rfl, Complex.re_sum] at h
  simpa [Complex.mul_conj] using h

omit hR in
/-- Nonzero entries of a row (or column) all but one vanish. -/
theorem others_zero {f : Fin e → ℂ} (hf : ∑ k, Complex.normSq (f k) = 1) {S : Finset (Fin e)}
    (hS : ∑ k ∈ S, Complex.normSq (f k) = 1) {k : Fin e} (hk : k ∉ S) : f k = 0 := by
  have hsplit := Finset.sum_add_sum_compl S (fun k => Complex.normSq (f k))
  rw [hf, hS] at hsplit
  have h0 : ∑ j ∈ Sᶜ, Complex.normSq (f j) = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (f j))).mp h0 k
    (Finset.mem_compl.mpr hk)
  exact Complex.normSq_eq_zero.mp this

/-- No row of the degree-one coefficient matrix has three nonzero entries. -/
theorem not_three (l : Fin e) {c d k : Fin e} (hcd : c ≠ d) (hck : c ≠ k) (hdk : d ≠ k)
    (hc : hR.coef l c ≠ 0) (hd : hR.coef l d ≠ 0) (hk : hR.coef l k ≠ 0) : False :=
  three_orth hc hd hk (hR.row_pair l hcd) (hR.row_pair l hck) (hR.row_pair l hdk)

omit hR in
/-- The value of the leading coefficient at `(0, e_l)`. -/
theorem filter_zero_unit (l : Fin e) :
    Finset.univ.filter (fun y : Cube e => ∀ c, (0 : Cube e) c = unitVec l c → y c = (0 : Cube e) c) =
      {0, unitVec l} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Pi.zero_apply]
  constructor
  · intro h
    have off : ∀ c, c ≠ l → y c = 0 := fun c hc => h c (by rw [unitVec_ne hc])
    rcases zmod2_cases (y l) with hl | hl
    · left; funext c
      by_cases hc : c = l
      · subst hc; exact hl
      · exact off c hc
    · right; funext c
      by_cases hc : c = l
      · subst hc; rw [hl, unitVec_self]
      · rw [off c hc, unitVec_ne hc]
  · rintro (rfl | rfl) c hc
    · rfl
    · by_cases h : c = l
      · subst h; rw [unitVec_self] at hc; exact absurd hc (by decide)
      · exact unitVec_ne h

/-- The leading coefficient at `0` and `e_l` is `2 - 2 conj(coef_ll)`. -/
theorem lead_zero_unit (l : Fin e) : lead R 0 (unitVec l) = 2 - 2 * star (hR.coef l l) := by
  unfold lead
  rw [filter_zero_unit, Finset.sum_pair]
  · rw [hR.zero, hR.zero_left, hR.zero, hR.value_unit]
    simp only [star_one, mul_one, one_mul, star_sub, star_mul', star_ofNat]
    ring
  · intro h
    have := congrFun h l
    rw [unitVec_self] at this
    simp at this

/-- If `coef_ll ≠ 1`, the leading coefficient at `0` and `e_l` is nonzero. -/
theorem lead_zero_unit_ne {l : Fin e} (hl : hR.coef l l ≠ 1) : lead R 0 (unitVec l) ≠ 0 := by
  rw [hR.lead_zero_unit]
  intro h
  apply hl
  have : star (hR.coef l l) = 1 := by linear_combination -h / 2
  rw [← star_star (hR.coef l l), this, star_one]

omit hR in
/-- Bits of `e_l + e_l'`. -/
theorem pair_apply {l l' : Fin e} (hll : l ≠ l') (j : Fin e) :
    (unitVec l + unitVec l') j = if j = l ∨ j = l' then 1 else 0 := by
  simp only [Pi.add_apply, unitVec_apply]
  by_cases h1 : j = l
  · subst h1; simp [hll]
  · by_cases h2 : j = l'
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- **The four-cycle exact zero.** -/
theorem gram_zero_cycle (ρ : Fin e → ℝ) {l c : Fin e} (hlc : l ≠ c)
    (hl : ∀ k, hR.coef l k ≠ 0 → k = l ∨ k = c) (hc : ∀ k, hR.coef c k ≠ 0 → k = l ∨ k = c)
    (k : ℕ) : testGram ρ k R (unitVec l) (unitVec c) = 0 := by
  apply testGram_eq_zero
  intro v hv
  have hvl : v l = 0 := hv l (by rw [unitVec_self, unitVec_ne hlc]; decide)
  have hvc : v c = 0 := hv c (by rw [unitVec_self, unitVec_ne (Ne.symm hlc)]; decide)
  by_cases hv0 : v = 0
  · subst hv0
    unfold wcoef
    simp only [walsh_zero_left, mul_one]
    exact hR.orth _ _ (fun h => hlc (unitVec_injective h))
  · unfold wcoef
    have hf : ∀ y, R (unitVec l) y * star (R (unitVec c) y) * walsh v y =
        (∑ k, hR.coef l k * walsh (unitVec k) y) *
          (∑ k', star (hR.coef c k') * walsh (unitVec k') y) * walsh v y := by
      intro y; rw [hR.expand, hR.star_expand]
    simp_rw [hf]
    rw [sum_pair_walsh]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => ?_)
    by_cases hk : hR.coef l k = 0
    · simp [hk]
    by_cases hk' : hR.coef c k' = 0
    · simp [hk']
    rw [ite_eq_right, mul_zero]
    intro heq
    have hkk : k ∈ ({l, c} : Finset (Fin e)) := by
      rcases hl k hk with h | h <;> simp [h]
    by_cases hkk' : k = k'
    · subst hkk'; apply hv0; rw [← heq, cube_add_self]
    · have := congrFun heq k
      rw [Pi.add_apply, unitVec_self, unitVec_ne hkk'] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hkk
      rcases hkk with rfl | rfl
      · rw [hvl] at this; exact absurd this (by decide)
      · rw [hvc] at this; exact absurd this (by decide)

/-- **The four-cube exact zero.** -/
theorem gram_zero_cube (ρ : Fin e → ℝ) {l l' c d : Fin e} (hll : l ≠ l') (hcl : c ≠ l) (hcl' : c ≠ l')
    (hcd : c ≠ d) (hdl : d ≠ l) (hdl' : d ≠ l')
    (hc : ∀ k, hR.coef c k ≠ 0 → k = l ∨ k = l')
    (hx : ∀ y, R (unitVec l + unitVec l') y = walsh (unitVec c + unitVec d) y) (k : ℕ) :
    testGram ρ k R (unitVec c) (unitVec l + unitVec l') = 0 := by
  apply testGram_eq_zero
  intro v hv
  have hvc : v c = 0 := hv c (by rw [unitVec_self, pair_apply hll]; simp [hcl, hcl'])
  have hf : (fun y => R (unitVec c) y * star (R (unitVec l + unitVec l') y)) =
      fun y => ∑ k, hR.coef c k * walsh (unitVec k + (unitVec c + unitVec d)) y := by
    funext y
    rw [hx, star_walsh, hR.expand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [walsh_add_left]; ring
  rw [hf, wcoef_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : hR.coef c k = 0
  · simp [hk, wcoef]
  rw [wcoef_smul, wcoef_walsh', ite_eq_right, mul_zero]
  intro heq
  have := congrFun heq c
  rw [hvc, Pi.add_apply, Pi.add_apply, unitVec_self, unitVec_ne hcd] at this
  have hkc : k ≠ c := by rcases hc k hk with rfl | rfl <;> [exact Ne.symm hcl; exact Ne.symm hcl']
  rw [unitVec_ne (Ne.symm hkc)] at this
  exact absurd this (by decide)

/-- For distinct `l, l'`, if row `e_l + e_l'` is the Walsh character of `e_c + e_d` with `c, d`
    both outside `{l, l'}`, the leading coefficient at `0` and `e_l + e_l'` is nonzero. -/
theorem lead_zero_pair {l l' c d : Fin e} (hll : l ≠ l') (hcl : c ≠ l) (hcl' : c ≠ l')
    (hdl : d ≠ l) (hdl' : d ≠ l')
    (hx : ∀ y, R (unitVec l + unitVec l') y = walsh (unitVec c + unitVec d) y) :
    lead R 0 (unitVec l + unitVec l') ≠ 0 := by
  unfold lead
  set S := Finset.univ.filter
    (fun y : Cube e => ∀ j, (0 : Cube e) j = (unitVec l + unitVec l') j → y j = (0 : Cube e) j)
  have hval : ∀ y ∈ S, R 0 y * star (R (unitVec l + unitVec l') y) = 1 := by
    intro y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply] at hy
    have hyc : y c = 0 := hy c (by rw [pair_apply hll]; simp [hcl, hcl'])
    have hyd : y d = 0 := hy d (by rw [pair_apply hll]; simp [hdl, hdl'])
    rw [hR.zero_left, hx, star_walsh, walsh_add_left, walsh_unitVec, walsh_unitVec, hyc, hyd,
      bitSign_zero]
    ring
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (0 : Cube e) ∈ S := by simp [S]
  exact_mod_cast (Finset.card_pos.mpr ⟨0, this⟩).ne'

variable {ρ : Fin e → ℝ}

/-- **The diagonal of `A` is one** under the test Lemma 35.6. -/
theorem coef_diag (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1) (htest : GramTransitive ρ R)
    (l : Fin e) : hR.coef l l = 1 := by
  by_contra hll
  -- a second entry of row `l`
  obtain ⟨c, hcl, hc⟩ : ∃ c, c ≠ l ∧ hR.coef l c ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hll
    rw [← hR.rowSum l, Finset.sum_eq_single l]
    · intro b _ hb; exact hno b hb
    · simp
  -- the four-cycle case
  have cycle : (∀ k, hR.coef l k ≠ 0 → k = l ∨ k = c) → (∀ k, hR.coef c k ≠ 0 → k = l ∨ k = c) →
      False := by
    intro hl hcc
    have hccc : hR.coef c c ≠ 1 := by
      intro h
      have hs := hR.rowSum c
      rw [Finset.sum_eq_add_of_mem l c (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hcl)
        (fun k _ hk => by
          by_contra hk'
          rcases hcc k hk' with rfl | rfl
          · exact hk.1 rfl
          · exact hk.2 rfl)] at hs
      rw [h, hR.coef_symm] at hs
      exact hc (by linear_combination hs)
    exact false_of_triangle h0 h1 htest (hR.lead_zero_unit_ne hll) (hR.lead_zero_unit_ne hccc)
      (hR.gram_zero_cycle ρ (Ne.symm hcl) hl hcc)
  by_cases hl0 : hR.coef l l = 0
  · by_cases hd : ∃ d, d ≠ c ∧ hR.coef l d ≠ 0
    · -- the four-cube case
      obtain ⟨d, hdc, hd⟩ := hd
      have hdl : d ≠ l := fun h => hd (by rw [h]; exact hl0)
      have supp_l : ∀ k, hR.coef l k ≠ 0 → k = c ∨ k = d := by
        intro k hk
        by_contra h; push Not at h
        exact hR.not_three l (Ne.symm hdc) (Ne.symm h.1) (Ne.symm h.2) hc hd hk
      -- a second row on `{c, d}`
      obtain ⟨l', hl'l, hl'c, hl'd⟩ : ∃ l', l' ≠ l ∧ hR.coef l' c ≠ 0 ∧ hR.coef l' d ≠ 0 := by
        by_contra hno
        push Not at hno
        have hco := hR.col_orth c d
        rw [ite_eq_right (Ne.symm hdc), Finset.sum_eq_single l] at hco
        · exact mul_ne_zero hc ((star_ne_zero).mpr hd) hco
        · intro b _ hb
          by_cases hbc : hR.coef b c = 0
          · rw [hbc, zero_mul]
          · rw [hno b hb hbc, star_zero, mul_zero]
        · simp
      have supp_l' : ∀ k, hR.coef l' k ≠ 0 → k = c ∨ k = d := by
        intro k hk
        by_contra h; push Not at h
        exact hR.not_three l' (Ne.symm hdc) (Ne.symm h.1) (Ne.symm h.2) hl'c hl'd hk
      -- the 2 × 2 block is unitary
      have rowsum2 : ∀ m, (∀ k, hR.coef m k ≠ 0 → k = c ∨ k = d) →
          Complex.normSq (hR.coef m c) + Complex.normSq (hR.coef m d) = 1 := by
        intro m hm
        rw [← hR.row_normSq m, Finset.sum_eq_add_of_mem c d (Finset.mem_univ _) (Finset.mem_univ _)
          (Ne.symm hdc) (fun k _ hk => by
            by_contra hk'
            rcases hm k (fun h => hk' (by rw [h, Complex.normSq_zero])) with rfl | rfl
            · exact hk.1 rfl
            · exact hk.2 rfl)]
      have hrl := rowsum2 l supp_l
      have hrl' := rowsum2 l' supp_l'
      have horth : hR.coef l c * star (hR.coef l' c) + hR.coef l d * star (hR.coef l' d) = 0 := by
        have h := hR.row_orth l l'
        rw [ite_eq_right (Ne.symm hl'l), Finset.sum_eq_add_of_mem c d (Finset.mem_univ _)
          (Finset.mem_univ _) (Ne.symm hdc) (fun k _ hk => by
            by_contra hk'
            have hk'' : hR.coef l k ≠ 0 := fun h => hk' (by rw [h, zero_mul])
            rcases supp_l k hk'' with rfl | rfl
            · exact hk.1 rfl
            · exact hk.2 rfl)] at h
        exact h
      have hns : Complex.normSq (hR.coef l c) * Complex.normSq (hR.coef l' c) =
          Complex.normSq (hR.coef l d) * Complex.normSq (hR.coef l' d) := by
        have := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left horth)
        simpa [Complex.normSq_mul, Complex.normSq_neg] using this
      have colc : Complex.normSq (hR.coef l c) + Complex.normSq (hR.coef l' c) = 1 := by
        linear_combination hns + (Complex.normSq (hR.coef l' d)) * hrl +
          (1 - Complex.normSq (hR.coef l c)) * hrl'
      have cold : Complex.normSq (hR.coef l d) + Complex.normSq (hR.coef l' d) = 1 := by
        linear_combination -hns + (Complex.normSq (hR.coef l' c)) * hrl +
          (1 - Complex.normSq (hR.coef l d)) * hrl'
      have colzero : ∀ m, m ≠ l → m ≠ l' → ∀ j, j = c ∨ j = d → hR.coef m j = 0 := by
        intro m hm hm' j hj
        have hcol := hR.col_normSq j
        apply others_zero hcol (S := {l, l'})
        · rw [Finset.sum_pair (Ne.symm hl'l)]
          rcases hj with rfl | rfl
          · exact colc
          · exact cold
        · simp [hm, hm']
      -- the rows `c` and `d`
      have supp_c : ∀ k, hR.coef c k ≠ 0 → k = l ∨ k = l' := by
        intro k hk
        by_contra h; push Not at h
        apply hk
        rw [← hR.coef_symm]; exact colzero k h.1 h.2 c (Or.inl rfl)
      have supp_d : ∀ k, hR.coef d k ≠ 0 → k = l ∨ k = l' := by
        intro k hk
        by_contra h; push Not at h
        apply hk
        rw [← hR.coef_symm]; exact colzero k h.1 h.2 d (Or.inr rfl)
      have hl'c' : c ≠ l' := by
        intro h; subst h
        rcases supp_c d (by rw [hR.coef_symm] at *; exact hl'd) with h | h
        · exact hdl h
        · exact hdc h
      have hl'd' : d ≠ l' := by
        intro h; subst h
        rcases supp_d c (by rw [hR.coef_symm] at *; exact hl'c) with h | h
        · exact hcl h
        · exact hdc h.symm
      have hll' : l ≠ l' := Ne.symm hl'l
      -- the row of `e_l + e_l'`
      have hrow : ∀ y, R (unitVec l + unitVec l') y = walsh (unitVec c + unitVec d) y := by
        apply hR.row_eq_walsh
        intro v hv
        have hxone : ∀ j, (j = l ∨ j = l') → (unitVec l + unitVec l') j = 1 := by
          intro j hj; rw [pair_apply hll', ite_eq_left hj]
        by_cases hvc : v c = 0
        · exact hR.col_one (fun j hj => hxone j (by
            by_contra h; push Not at h; exact hj (colzero j h.1 h.2 c (Or.inl rfl)))) hvc
        by_cases hvd : v d = 0
        · exact hR.col_one (fun j hj => hxone j (by
            by_contra h; push Not at h; exact hj (colzero j h.1 h.2 d (Or.inr rfl)))) hvd
        obtain ⟨k, hkc, hkd, hk⟩ : ∃ k, k ≠ c ∧ k ≠ d ∧ v k = 1 := by
          by_contra hno
          push Not at hno
          apply hv
          funext j
          rw [Pi.add_apply, unitVec_apply, unitVec_apply]
          by_cases hjc : j = c
          · subst hjc; rw [ite_eq_left rfl, ite_eq_right (Ne.symm hdc)]
            exact zmod2_eq_one_of_ne_zero hvc
          · by_cases hjd : j = d
            · subst hjd; rw [ite_eq_right hjc, ite_eq_left rfl]
              exact zmod2_eq_one_of_ne_zero hvd
            · rw [ite_eq_right hjc, ite_eq_right hjd]
              rcases zmod2_cases (v j) with h | h
              · simpa using h
              · exact absurd h (hno j hjc hjd)
        apply hR.col_zero (c := k) _ hk
        intro j hj
        rw [pair_apply hll', ite_eq_right]
        rintro (rfl | rfl)
        · rcases supp_l k hj with h | h
          · exact hkc h
          · exact hkd h
        · rcases supp_l' k hj with h | h
          · exact hkc h
          · exact hkd h
      have hcc : hR.coef c c ≠ 1 := by
        rw [colzero c hcl hl'c' c (Or.inl rfl)]; exact zero_ne_one
      exact false_of_triangle h0 h1 htest (hR.lead_zero_unit_ne hcc)
        (hR.lead_zero_pair hll' hcl hl'c' hdl hl'd' hrow)
        (hR.gram_zero_cube ρ hll' hcl hl'c' (Ne.symm hdc) hdl hl'd' supp_c hrow)
    · -- a single off-diagonal entry
      push Not at hd
      have supp_l : ∀ k, hR.coef l k ≠ 0 → k = l ∨ k = c := fun k hk => Or.inr (by
        by_contra h; exact hk (hd k h))
      have hlc1 : hR.coef l c = 1 := by
        rw [← hR.rowSum l, Finset.sum_eq_single c]
        · intro b _ hb; exact hd b hb
        · simp
      apply cycle supp_l
      intro k hk
      left
      by_contra hkl
      apply hk
      apply others_zero (hR.row_normSq c) (S := {l})
      · rw [Finset.sum_singleton, hR.coef_symm, hlc1, Complex.normSq_one]
      · simpa using hkl
  · -- a nonzero diagonal entry
    have supp_l : ∀ k, hR.coef l k ≠ 0 → k = l ∨ k = c := by
      intro k hk
      by_contra h; push Not at h
      exact hR.not_three l hcl.symm (Ne.symm h.1) (Ne.symm h.2) hl0 hc hk
    apply cycle supp_l
    intro k hk
    by_contra h; push Not at h
    have hcl0 : hR.coef c l ≠ 0 := by rw [hR.coef_symm]; exact hc
    have hcc0 : hR.coef c c = 0 := by
      by_contra hcc
      exact hR.not_three c (Ne.symm hcl) (Ne.symm h.1) (Ne.symm h.2) hcl0 hcc hk
    have ho := hR.row_orth l c
    rw [ite_eq_right (Ne.symm hcl), Finset.sum_eq_add_of_mem l c (Finset.mem_univ _)
      (Finset.mem_univ _) (Ne.symm hcl) (fun k _ hk => by
        by_contra hk'
        have hk'' : hR.coef l k ≠ 0 := fun h => hk' (by rw [h, zero_mul])
        rcases supp_l k hk'' with rfl | rfl
        · exact hk.1 rfl
        · exact hk.2 rfl), hcc0, star_zero, mul_zero, add_zero] at ho
    exact mul_ne_zero hl0 ((star_ne_zero).mpr hcl0) ho

/-- Under the test, `A = I`. -/
theorem coef_eq (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1) (htest : GramTransitive ρ R)
    (l c : Fin e) : hR.coef l c = if c = l then 1 else 0 := by
  split_ifs with h
  · subst h; exact hR.coef_diag h0 h1 htest c
  · apply others_zero (hR.row_normSq l) (S := {l})
    · rw [Finset.sum_singleton, hR.coef_diag h0 h1 htest l, Complex.normSq_one]
    · simpa using h

/-- **The dephased matrix is the character table** `R(x, y) = (-1)^{x·y}`. -/
theorem eq_walsh (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1) (htest : GramTransitive ρ R)
    (x y : Cube e) : R x y = walsh x y := by
  apply hR.row_eq_walsh
  intro v hv
  obtain ⟨c, hc⟩ : ∃ c, v c ≠ x c := by
    by_contra h; push Not at h; exact hv (funext h)
  have hA : ∀ j, hR.coef j c ≠ 0 → j = c := by
    intro j hj
    rw [hR.coef_eq h0 h1 htest] at hj
    by_contra h; exact hj (ite_eq_right (Ne.symm h))
  rcases zmod2_cases (x c) with hx | hx
  · apply hR.col_zero (c := c) (fun j hj => by rw [hA j hj]; exact hx)
    rw [hx] at hc; exact zmod2_eq_one_of_ne_zero hc
  · apply hR.col_one (c := c) (fun j hj => by rw [hA j hj]; exact hx)
    rw [hx] at hc
    rcases zmod2_cases (v c) with h | h
    · exact h
    · exact absurd h hc

end DephasedCube

/-! ### The phases `i^{|x|}` -/

/-- The sign of a sum in `ZMod 2` is the product of the signs. -/
theorem bitSign_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]

/-- The Hamming weight is the sum of the coordinate values. -/
theorem hamming_eq_sum (x : Cube e) : hamming x = ∑ c, (x c).val := by
  unfold hamming
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases zmod2_cases (x c) with h | h <;> rw [h] <;> rfl

/-- `i ^ |x|` is the product of `i ^ x_c` over the coordinates. -/
theorem i_pow_hamming (x : Cube e) : Complex.I ^ hamming x = ∏ c, Complex.I ^ (x c).val := by
  rw [hamming_eq_sum, Finset.prod_pow_eq_pow_sum]

/-- `i^{|x|} i^{|y|} (-1)^{x·y} = i^{|x + y|}`. -/
theorem i_pow_hamming_mul_walsh (x y : Cube e) :
    Complex.I ^ hamming x * Complex.I ^ hamming y * walsh x y = Complex.I ^ hamming (x + y) := by
  rw [i_pow_hamming, i_pow_hamming, i_pow_hamming, walsh, bitSign_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.add_apply]
  rcases zmod2_cases (x c) with hx | hx <;> rcases zmod2_cases (y c) with hy | hy <;>
    rw [hx, hy]
  · simp [bitSign_zero]
  · simp [bitSign_zero]
  · simp [bitSign_zero]
  · have h2 : (1 + 1 : ZMod 2) = 0 := rfl
    rw [h2, mul_one, bitSign_one]
    have h1v : (1 : ZMod 2).val = 1 := rfl
    rw [h1v]
    simp

/-! ### The graded cube -/

/-- **(Lemma 35.6)**: a graded symmetric complex Hadamard matrix of
diagonal one on `F₂^e` whose Gram test matrices have complete support
components is `ε(x) ε(y) i^{|x + y|}`, `G = D_ε W(i)^{⊗e} D_ε`. -/
theorem graded_cube_eq_ising {G : Matrix (Cube e) (Cube e) ℂ}
    (unimod : ∀ x y, star (G x y) * G x y = 1)
    (orth : ∀ x x', x ≠ x' → ∑ y, G x y * star (G x' y) = 0)
    (symm : ∀ x y, G y x = G x y) (diag : ∀ x, G x x = 1) (graded : IsGraded G)
    {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1) (htest : GramTransitive ρ G) :
    ∃ ε : Cube e → ℂ, (∀ x, ε x = 1 ∨ ε x = -1) ∧
      ∀ x y, G x y = ε x * ε y * Complex.I ^ hamming (x + y) := by
  set r : Cube e → ℂ := fun x => G x 0
  have hr : ∀ x, star (r x) * r x = 1 := fun x => unimod x 0
  have hr' : ∀ x, r x * star (r x) = 1 := fun x => by rw [mul_comm]; exact hr x
  set R : Matrix (Cube e) (Cube e) ℂ := fun x y => G x y * star (r x) * star (r y)
  have hRG : ∀ x y, G x y = r x * r y * R x y := by
    intro x y
    simp only [R]
    linear_combination (-(G x y) * (r y * star (r y))) * hr' x - G x y * hr' y
  have hpair : ∀ x x' y, R x y * star (R x' y) = (star (r x) * r x') * (G x y * star (G x' y)) := by
    intro x x' y
    simp only [R, star_mul', star_star]
    linear_combination (star (r x) * r x' * G x y * star (G x' y)) * hr' y
  have hR : DephasedCube R := by
    refine ⟨fun x y => ?_, fun x x' hxx => ?_, fun x y => ?_, fun x => ?_, fun x x' v hv => ?_⟩
    · simp only [R, star_mul', star_star]
      linear_combination (star (r x) * r x * star (r y) * r y) * unimod x y +
        (star (r y) * r y) * hr x + hr y
    · simp_rw [hpair, ← Finset.mul_sum, orth x x' hxx, mul_zero]
    · simp only [R]; rw [symm]; ring
    · simp only [R, r]
      have h00 : G 0 0 = 1 := diag 0
      rw [h00, star_one, mul_one]
      exact hr' x
    · have := graded x x' v hv
      have hf : (fun y => R x y * star (R x' y)) =
          fun y => (star (r x) * r x') * (G x y * star (G x' y)) := funext (hpair x x')
      rw [hf, wcoef_smul, this, mul_zero]
  have htestR : GramTransitive ρ R := by
    have hg : ∀ k x x', testGram ρ k R x x' = (star (r x) * r x') * testGram ρ k G x x' := by
      intro k x x'
      unfold testGram
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hpair]; ring
    have hne : ∀ x x', star (r x) * r x' ≠ 0 := by
      intro x x' h
      rcases mul_eq_zero.mp h with h | h
      · have := hr x; rw [h, zero_mul] at this; exact zero_ne_one this
      · have := hr x'; rw [h, mul_zero] at this; exact zero_ne_one this
    intro k hk a b c hab hbc
    rw [hg] at hab hbc ⊢
    exact mul_ne_zero (hne a c) (htest k hk a b c (right_ne_zero_of_mul hab) (right_ne_zero_of_mul hbc))
  have hw := hR.eq_walsh h0 h1 htestR
  set ε : Cube e → ℂ := fun x => r x * star (Complex.I ^ hamming x)
  have hIu : ∀ x : Cube e, star (Complex.I ^ hamming x) * Complex.I ^ hamming x = 1 := by
    intro x
    rw [star_pow, ← mul_pow]
    simp
  have hε2 : ∀ x, ε x * ε x = 1 := by
    intro x
    have hd := diag x
    rw [hRG, hw] at hd
    have hI := i_pow_hamming_mul_walsh x x
    rw [cube_add_self, hamming_zero, pow_zero] at hI
    simp only [ε]
    linear_combination hd - (r x * r x * star (Complex.I ^ hamming x) *
      star (Complex.I ^ hamming x)) * hI + (r x * r x * walsh x x *
        (star (Complex.I ^ hamming x) * Complex.I ^ hamming x + 1)) * hIu x
  refine ⟨ε, fun x => ?_, fun x y => ?_⟩
  · have h := hε2 x
    have : (ε x - 1) * (ε x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rw [hRG, hw, ← i_pow_hamming_mul_walsh]
    simp only [ε]
    linear_combination (-(r x * r y * walsh x y * (star (Complex.I ^ hamming y) *
      Complex.I ^ hamming y))) * hIu x - (r x * r y * walsh x y) * hIu y

end SymPlGH.Hardness.Ordinary.Chart
