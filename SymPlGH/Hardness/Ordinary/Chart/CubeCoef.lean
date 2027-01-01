module

public import SymPlGH.Hardness.Ordinary.Chart.Walsh

/-!
# The degree-one coefficients of a graded dephased cube matrix

See Section 35. Let `R` be a symmetric
complex Hadamard matrix on `F₂^e`, dephased (`R(x, 0) = 1`) and graded. Its
rows `f_x = R(x, ·)` are homogeneous of Walsh degree `|x|`, and the
coefficients `A_lc` of `f_{e_l} = Σ_c A_lc χ_c` form a symmetric unitary
matrix with row sums one, any two entries of a row satisfying
`A_lc conj A_ld + A_ld conj A_lc = 0`. The **column lemma**: if every row
`l` with `A_lc ≠ 0` has `x_l = 0`, no Walsh monomial of `f_x` contains `c`;
if every such row has `x_l = 1`, every monomial of `f_x` contains `c`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {e : ℕ}

/-! ### Bits and weights -/

/-- A nonzero element of `ZMod 2` is one. -/
theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

/-- Every element of `ZMod 2` is zero or one. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- The unit vector at `c` has entry one at `c` and zero elsewhere. -/
theorem unitVec_apply (c d : Fin e) : unitVec c d = if d = c then 1 else 0 := by
  simp [unitVec, Pi.single_apply]

/-- The unit vector at `c` has entry one at `c`. -/
theorem unitVec_self (c : Fin e) : unitVec c c = 1 := by simp [unitVec_apply]

/-- The unit vector at `c` vanishes away from `c`. -/
theorem unitVec_ne {c d : Fin e} (h : d ≠ c) : unitVec c d = 0 := by simp [unitVec_apply, h]

/-- Distinct coordinates give distinct unit vectors. -/
theorem unitVec_injective : Function.Injective (unitVec (e := e)) := by
  intro a b h
  have := congrFun h a
  rw [unitVec_self, unitVec_apply] at this
  by_contra hab
  rw [ite_eq_right hab] at this
  exact one_ne_zero this

/-- Adding the unit vector at `c` flips coordinate `c` and leaves the others unchanged. -/
theorem add_unitVec_apply (v : Cube e) (c d : Fin e) :
    (v + unitVec c) d = if d = c then v d + 1 else v d := by
  simp only [Pi.add_apply, unitVec_apply]
  split_ifs <;> simp

/-- Flipping a zero coordinate adds it to the support. -/
theorem support_add_unitVec_of_zero {v : Cube e} {c : Fin e} (hv : v c = 0) :
    Finset.univ.filter (fun d => (v + unitVec c) d ≠ 0) =
      insert c (Finset.univ.filter fun d => v d ≠ 0) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, add_unitVec_apply]
  by_cases hd : d = c
  · subst hd; simp [hv]
  · simp [hd]

/-- Flipping a one coordinate removes it from the support. -/
theorem support_add_unitVec_of_one {v : Cube e} {c : Fin e} (hv : v c = 1) :
    Finset.univ.filter (fun d => (v + unitVec c) d ≠ 0) =
      (Finset.univ.filter fun d => v d ≠ 0).erase c := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, add_unitVec_apply]
  by_cases hd : d = c
  · subst hd; simp [hv]; decide
  · simp [hd]

/-- Flipping a zero coordinate raises the Hamming weight by one. -/
theorem hamming_add_unitVec_of_zero {v : Cube e} {c : Fin e} (hv : v c = 0) :
    hamming (v + unitVec c) = hamming v + 1 := by
  unfold hamming
  rw [support_add_unitVec_of_zero hv, Finset.card_insert_of_notMem]
  simp [hv]

/-- Flipping a one coordinate lowers the Hamming weight by one. -/
theorem hamming_add_unitVec_of_one {v : Cube e} {c : Fin e} (hv : v c = 1) :
    hamming (v + unitVec c) + 1 = hamming v := by
  unfold hamming
  rw [support_add_unitVec_of_one hv, Finset.card_erase_add_one]
  simp [hv]

/-- The zero vector has Hamming weight zero. -/
@[simp] theorem hamming_zero : hamming (0 : Cube e) = 0 := by simp [hamming]

/-- A unit vector has Hamming weight one. -/
theorem hamming_unitVec (c : Fin e) : hamming (unitVec c) = 1 := by
  have := hamming_add_unitVec_of_zero (v := (0 : Cube e)) (c := c) rfl
  rwa [zero_add, hamming_zero] at this

/-- A vector of Hamming weight one is a unit vector. -/
theorem eq_unitVec_of_hamming_eq_one {v : Cube e} (hv : hamming v = 1) : ∃ c, v = unitVec c := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hv
  refine ⟨c, funext fun d => ?_⟩
  have hd : v d ≠ 0 ↔ d = c := by
    have := congrArg (d ∈ ·) hc
    simpa using this
  rw [unitVec_apply]
  by_cases h : d = c
  · rw [ite_eq_left h]; exact zmod2_eq_one_of_ne_zero (hd.mpr h)
  · rw [ite_eq_right h]; by_contra h'; exact h (hd.mp h')

/-- The character of `e_k` at `e_c` is `-1` when `k = c` and `1` otherwise. -/
theorem walsh_unitVec_unitVec (k c : Fin e) :
    walsh (unitVec k) (unitVec c) = if k = c then -1 else 1 := by
  rw [walsh_unitVec, unitVec_apply]
  by_cases h : k = c
  · rw [ite_eq_left h, ite_eq_left h, bitSign_one]
  · rw [ite_eq_right h, ite_eq_right h, bitSign_zero]

/-- The sum of a function over the cube when it vanishes off the unit vectors. -/
theorem sum_eq_sum_unitVec (F : Cube e → ℂ) (hF : ∀ v, hamming v ≠ 1 → F v = 0) :
    ∑ v, F v = ∑ c, F (unitVec c) := by
  rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := unitVec)
    (fun a _ b _ h => unitVec_injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  apply hF
  intro h1
  obtain ⟨c, rfl⟩ := eq_unitVec_of_hamming_eq_one h1
  exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ c))

/-! ### Dephased graded cube matrices -/

/-- A symmetric, dephased, graded complex Hadamard matrix on the cube. -/
structure DephasedCube (R : Matrix (Cube e) (Cube e) ℂ) : Prop where
  unimod : ∀ x y, star (R x y) * R x y = 1
  orth : ∀ x x', x ≠ x' → ∑ y, R x y * star (R x' y) = 0
  symm : ∀ x y, R y x = R x y
  zero : ∀ x, R x 0 = 1
  graded : IsGraded R

namespace DephasedCube

variable {R : Matrix (Cube e) (Cube e) ℂ}

/-- The coefficient `A_lc` of `χ_c` in `f_{e_l}`. -/
def coef (_hR : DephasedCube R) (l c : Fin e) : ℂ :=
  ((2 : ℂ) ^ e)⁻¹ * wcoef (R (unitVec l)) (unitVec c)

/-- The matrix `A`. -/
def amat (hR : DephasedCube R) : Matrix (Fin e) (Fin e) ℂ := fun l c => hR.coef l c

variable (hR : DephasedCube R)
include hR

/-- A dephased cube matrix has the row of ones at zero. -/
theorem zero_left (y : Cube e) : R 0 y = 1 := by rw [hR.symm, hR.zero]

/-- Each row of a graded cube matrix is homogeneous of degree the Hamming weight of its index. -/
theorem hom (x : Cube e) : IsHom (hamming x) (R x) := by
  have h := hR.graded x 0
  rw [add_zero] at h
  intro v hv
  have := h v hv
  simpa [hR.zero_left] using this

/-- A unit row of a graded dephased cube matrix is a combination of degree-one Walsh characters
    with the coefficients `coef`. -/
theorem expand (l : Fin e) (y : Cube e) :
    R (unitVec l) y = ∑ c, hR.coef l c * walsh (unitVec c) y := by
  rw [walsh_inversion (R (unitVec l)) y, Finset.mul_sum]
  rw [sum_eq_sum_unitVec]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [coef]; ring
  · intro v hv
    rw [hR.hom (unitVec l) v (by rwa [hamming_unitVec]), zero_mul, mul_zero]

/-- The conjugate of a unit row is the corresponding combination with conjugate coefficients. -/
theorem star_expand (l : Fin e) (y : Cube e) :
    star (R (unitVec l) y) = ∑ c, star (hR.coef l c) * walsh (unitVec c) y := by
  rw [hR.expand, star_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul', star_walsh]

/-- The degree-one coefficients of each unit row sum to one. -/
theorem rowSum (l : Fin e) : ∑ c, hR.coef l c = 1 := by
  have := hR.expand l 0
  rw [hR.zero] at this
  simpa using this.symm

/-- The entry at two unit vectors is `1 - 2 coef`. -/
theorem value_unit (l c : Fin e) : R (unitVec l) (unitVec c) = 1 - 2 * hR.coef l c := by
  rw [hR.expand]
  simp_rw [walsh_unitVec_unitVec]
  have : ∀ k, hR.coef l k * (if k = c then -1 else 1) = hR.coef l k - 2 * (if k = c then hR.coef l k else 0) := by
    intro k; split_ifs <;> ring
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hR.rowSum]

/-- The degree-one coefficient matrix is symmetric. -/
theorem coef_symm (l c : Fin e) : hR.coef c l = hR.coef l c := by
  have h1 := hR.value_unit l c
  have h2 := hR.value_unit c l
  rw [hR.symm] at h2
  linear_combination (h2 - h1) / 2

omit hR in
/-- Two degree-one characters are orthogonal, with squared norm `2 ^ e`. -/
theorem sum_walsh_unit_pair (k k' : Fin e) :
    ∑ y : Cube e, walsh (unitVec k) y * walsh (unitVec k') y = if k = k' then (2 : ℂ) ^ e else 0 := by
  simp_rw [← walsh_add_left, sum_walsh, cube_add_eq_zero_iff]
  by_cases h : k = k'
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (unitVec_injective h')), ite_eq_right h]

/-- Rows of `A` are orthonormal. -/
theorem row_orth (l m : Fin e) :
    ∑ k, hR.coef l k * star (hR.coef m k) = if l = m then 1 else 0 := by
  have hsum : ∑ y, R (unitVec l) y * star (R (unitVec m) y) =
      (2 : ℂ) ^ e * ∑ k, hR.coef l k * star (hR.coef m k) := by
    simp_rw [hR.expand l, hR.star_expand m, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := Cube e)]
    have : ∀ k k', ∑ y : Cube e, hR.coef l k * walsh (unitVec k) y *
        (star (hR.coef m k') * walsh (unitVec k') y) =
        hR.coef l k * star (hR.coef m k') * (if k = k' then (2 : ℂ) ^ e else 0) := by
      intro k k'
      rw [← sum_walsh_unit_pair, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    simp_rw [this]
    simp [mul_comm]
  by_cases hlm : l = m
  · subst hlm
    have h1 : ∑ y, R (unitVec l) y * star (R (unitVec l) y) = (2 : ℂ) ^ e := by
      have hu : ∀ y, R (unitVec l) y * star (R (unitVec l) y) = 1 := fun y => by
        rw [mul_comm]; exact hR.unimod _ _
      simp_rw [hu]
      simp
    rw [h1] at hsum
    rw [ite_eq_left rfl]
    have := two_pow_ne_zero (e := e)
    field_simp at hsum ⊢
    linear_combination -hsum
  · have h0 := hR.orth _ _ (fun h => hlm (unitVec_injective h))
    rw [h0] at hsum
    rw [ite_eq_right hlm]
    exact (mul_eq_zero.mp hsum.symm).resolve_left two_pow_ne_zero

/-- The degree-one coefficient matrix is unitary. -/
theorem amat_mul_conjTranspose : hR.amat * hR.amatᴴ = 1 := by
  ext l m
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, amat, Matrix.one_apply]
  exact hR.row_orth l m

/-- Columns of `A` are orthonormal, in the form `Σ_l A_lc conj A_lk = δ_ck`. -/
theorem col_orth (c k : Fin e) :
    ∑ l, hR.coef l c * star (hR.coef l k) = if c = k then 1 else 0 := by
  have h := mul_eq_one_comm.mp hR.amat_mul_conjTranspose
  have hck := congrFun (congrFun h c) k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, amat, Matrix.one_apply] at hck
  have := congrArg star hck
  rw [star_sum] at this
  simp only [star_mul', star_star] at this
  rw [this]
  by_cases h' : c = k
  · subst h'; simp
  · rw [ite_eq_right h', star_zero]

omit hR in
/-- For distinct `c, d`, a sum of two unit vectors equals `e_c + e_d` exactly when the pair is `(c,
    d)` or `(d, c)`. -/
theorem pair_char {k k' c d : Fin e} (hcd : c ≠ d) :
    unitVec k + unitVec k' = unitVec c + unitVec d ↔ (k = c ∧ k' = d) ∨ (k = d ∧ k' = c) := by
  constructor
  · intro h
    have hc := congrFun h c
    simp only [Pi.add_apply, unitVec_apply, ite_eq_right hcd] at hc
    by_cases hkc : c = k
    · subst hkc
      left; refine ⟨rfl, ?_⟩
      exact unitVec_injective (add_left_cancel h)
    · rw [ite_eq_right hkc] at hc
      by_cases hk'c : c = k'
      · subst hk'c
        right; refine ⟨?_, rfl⟩
        rw [add_comm (unitVec c) (unitVec d)] at h
        exact unitVec_injective (add_right_cancel h)
      · rw [ite_eq_right hk'c] at hc; exact absurd hc (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

omit hR in
/-- The Walsh coefficient of a product of two degree-one combinations collects the pairs of unit
    vectors summing to the given point. -/
theorem sum_pair_walsh (F G : Fin e → ℂ) (w : Cube e) :
    ∑ y, (∑ k, F k * walsh (unitVec k) y) * (∑ k', G k' * walsh (unitVec k') y) * walsh w y =
      (2 : ℂ) ^ e * ∑ k, ∑ k', F k * G k' * (if unitVec k + unitVec k' = w then 1 else 0) := by
  have h1 : ∀ y, (∑ k, F k * walsh (unitVec k) y) * (∑ k', G k' * walsh (unitVec k') y) *
      walsh w y = ∑ k, ∑ k', F k * G k' * walsh (unitVec k + unitVec k' + w) y := by
    intro y
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [walsh_add_left, walsh_add_left]; ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [← Finset.mul_sum, sum_walsh]
  simp only [cube_add_eq_zero_iff]
  split_ifs <;> ring

/-- **Pair orthogonality** within a row: from `|f_{e_l}|² = 1`. -/
theorem row_pair (l : Fin e) {c d : Fin e} (hcd : c ≠ d) :
    hR.coef l c * star (hR.coef l d) + hR.coef l d * star (hR.coef l c) = 0 := by
  have hwc : unitVec c + unitVec d ≠ (0 : Cube e) := by
    intro h
    have := congrFun h c
    simp [unitVec_apply, hcd] at this
  have h0 : ∑ y, R (unitVec l) y * star (R (unitVec l) y) * walsh (unitVec c + unitVec d) y = 0 := by
    have hu : ∀ y, R (unitVec l) y * star (R (unitVec l) y) = 1 := fun y => by
      rw [mul_comm]; exact hR.unimod _ _
    simp_rw [hu, one_mul, sum_walsh, ite_eq_right hwc]
  simp_rw [hR.star_expand l, hR.expand l] at h0
  rw [sum_pair_walsh] at h0
  simp_rw [pair_char hcd] at h0
  have expand2 : ∀ k, ∑ k', hR.coef l k * star (hR.coef l k') *
      (if (k = c ∧ k' = d) ∨ (k = d ∧ k' = c) then (1 : ℂ) else 0) =
      (if k = c then hR.coef l c * star (hR.coef l d) else 0) +
      (if k = d then hR.coef l d * star (hR.coef l c) else 0) := by
    intro k
    by_cases hkc : k = c
    · subst hkc
      rw [ite_eq_left rfl, ite_eq_right hcd, add_zero, Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb, hcd]
      · simp
    · by_cases hkd : k = d
      · subst hkd
        rw [ite_eq_right hkc, ite_eq_left rfl, zero_add, Finset.sum_eq_single c]
        · simp
        · intro b _ hb; simp [hb, hkc]
        · simp
      · rw [ite_eq_right hkc, ite_eq_right hkd, add_zero]
        refine Finset.sum_eq_zero fun k' _ => ?_
        simp [hkc, hkd]
  simp_rw [expand2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  exact (mul_eq_zero.mp h0).resolve_left two_pow_ne_zero

/-! ### The column lemma -/

/-- The Walsh coefficients of `f_x conj f_{e_l}`. -/
theorem wcoef_mul_star_unit (x : Cube e) (l : Fin e) (u : Cube e) :
    wcoef (fun y => R x y * star (R (unitVec l) y)) u =
      ∑ k, star (hR.coef l k) * wcoef (R x) (u + unitVec k) := by
  have hf : (fun y => R x y * star (R (unitVec l) y)) =
      fun y => ∑ k, star (hR.coef l k) * (R x y * walsh (unitVec k) y) := by
    funext y
    rw [hR.star_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hf, wcoef_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [wcoef_smul, wcoef_mul_walsh]

/-- When `x_l = 0`, the coefficient combination of the shifted Walsh coefficients of row `x`
    vanishes off weight `|x| + 1`. -/
theorem relation_of_zero {x : Cube e} {l : Fin e} (hxl : x l = 0) {u : Cube e}
    (hu : hamming u ≠ hamming x + 1) :
    ∑ k, star (hR.coef l k) * wcoef (R x) (u + unitVec k) = 0 := by
  rw [← hR.wcoef_mul_star_unit]
  apply hR.graded x (unitVec l) u
  rwa [hamming_add_unitVec_of_zero hxl]

/-- When `x_l = 1`, the coefficient combination of the shifted Walsh coefficients of row `x`
    vanishes off weight `|x| - 1`. -/
theorem relation_of_one {x : Cube e} {l : Fin e} (hxl : x l = 1) {u : Cube e}
    (hu : hamming u + 1 ≠ hamming x) :
    ∑ k, star (hR.coef l k) * wcoef (R x) (u + unitVec k) = 0 := by
  rw [← hR.wcoef_mul_star_unit]
  apply hR.graded x (unitVec l) u
  intro h
  apply hu
  rw [h, hamming_add_unitVec_of_one hxl]

/-- The degree-one coefficients combine shifted Walsh coefficients of a row back into the
    coefficient at the shift by `e_c`. -/
theorem combine (x : Cube e) (c : Fin e) (u : Cube e) :
    ∑ l, hR.coef l c * ∑ k, star (hR.coef l k) * wcoef (R x) (u + unitVec k) =
      wcoef (R x) (u + unitVec c) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k, ∑ l, hR.coef l c * (star (hR.coef l k) * wcoef (R x) (u + unitVec k)) =
      (if c = k then 1 else 0) * wcoef (R x) (u + unitVec k) := by
    intro k
    rw [← hR.col_orth c k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [this]
  simp

/-- **Column lemma, zero bits.** -/
theorem col_zero {x : Cube e} {c : Fin e} (hx : ∀ l, hR.coef l c ≠ 0 → x l = 0)
    {v : Cube e} (hv : v c = 1) : wcoef (R x) v = 0 := by
  by_cases hd : hamming v = hamming x
  · set u := v + unitVec c
    have hu : u c = 0 := by
      simp only [u, add_unitVec_apply, hv]; decide
    have hvu : v = u + unitVec c := by simp [u, add_assoc, cube_add_self]
    have hham : hamming u + 1 = hamming v := by
      rw [hvu, hamming_add_unitVec_of_zero hu]
    rw [hvu, ← hR.combine]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : hR.coef l c = 0
    · rw [hl, zero_mul]
    · rw [hR.relation_of_zero (hx l hl), mul_zero]
      omega
  · exact hR.hom x v hd

/-- **Column lemma, one bits.** -/
theorem col_one {x : Cube e} {c : Fin e} (hx : ∀ l, hR.coef l c ≠ 0 → x l = 1)
    {v : Cube e} (hv : v c = 0) : wcoef (R x) v = 0 := by
  by_cases hd : hamming v = hamming x
  · set u := v + unitVec c
    have hu : u c = 1 := by
      simp only [u, add_unitVec_apply, hv]; decide
    have hvu : v = u + unitVec c := by simp [u, add_assoc, cube_add_self]
    have hham : hamming u = hamming v + 1 := hamming_add_unitVec_of_zero hv
    rw [hvu, ← hR.combine]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : hR.coef l c = 0
    · rw [hl, zero_mul]
    · rw [hR.relation_of_one (hx l hl), mul_zero]
      omega
  · exact hR.hom x v hd

/-- A row with a single Walsh coefficient is that character. -/
theorem row_eq_walsh (x w : Cube e) (hw : ∀ v, v ≠ w → wcoef (R x) v = 0) (y : Cube e) :
    R x y = walsh w y := by
  have h := eq_of_wcoef_single (R x) w hw
  have h0 := h 0
  rw [hR.zero, walsh_zero_right, mul_one] at h0
  rw [h y, ← h0, one_mul]

end DephasedCube

end SymPlGH.Hardness.Ordinary.Chart
