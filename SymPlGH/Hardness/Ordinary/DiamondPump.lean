module

public import SymPlGH.Hardness.Ordinary.ChartInterface

@[expose] public section

attribute [local simp] Function.swap

/-!
# The alternating diamond of a pump is a full-row pump

Lemma 34.1, the matrix part.

Let `H` be a complex matrix with unimodular entries and orthogonal rows
and columns (`H H^* = H^* H = n I`), and `X` a real nonnegative positive
semidefinite matrix. The diamond
`Δ(X)(i, j) = Σ_{c,d} X(c, d) · Re(w_c \bar w_d)`, `w_c = H(c, i) \bar H(c, j)`,
is the real form of `Σ X(c, d) v_{cd} v_{cd}^*` with `v_{cd}(i) = H(c,i) \bar H(d,i)`.

* it is nonnegative, positive semidefinite, with diagonal `σ = Σ X` and row
  sums `n tr X` (`diam_nonneg`, `diam_posSemidef`, `diam_diag`,
  `diam_rowSum`);
* if the nonzero diagonal entries of `X` are one number and `Δ(X)` is a
  scaled idempotent, so is `X` (`flat_of_diam_flat`).

The flatness transfer follows Lemma 34.1 with two simplifications: the
row of a flat `Δ` takes only the values `0, σ`, from `Σ_k Δ(i,k)² = λσ`,
`Σ_k Δ(i,k) = λ` and `Δ(i,k) ≤ σ`, so no Perron–Frobenius argument is
needed; and the bound `|R_b| ≤ n / e` on a support row of `X` is the
column orthogonality `Σ_a |Σ_{j ∈ S} v_{ab}(j)|² = n |S|` restricted to the
support. The block form of `X` comes from the `3 × 3` positive
semidefinite test on `e_a - e_d + e_b`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Ordinary

open scoped BigOperators Matrix ComplexConjugate

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Positive semidefinite entry bounds -/

section PSD

variable {X : Matrix n n ℝ}

omit [DecidableEq n] in
/-- A positive semidefinite real matrix has nonnegative quadratic form. -/
theorem psd_quad (hX : X.PosSemidef) (x : n → ℝ) : 0 ≤ ∑ a, ∑ b, x a * X a b * x b := by
  have h := hX.dotProduct_mulVec_nonneg x
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h
  refine h.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

omit [Fintype n] [DecidableEq n] in
/-- A positive semidefinite real matrix is symmetric. -/
theorem psd_symm (hX : X.PosSemidef) (a b : n) : X b a = X a b := by
  have := congrFun (congrFun hX.isHermitian a) b
  simpa [Matrix.conjTranspose_apply] using this

omit [DecidableEq n] in
/-- **Cauchy–Schwarz** for a positive semidefinite matrix (the `2 × 2`
principal minor). -/
theorem psd_entry_sq_le (hX : X.PosSemidef) (a b : n) : X a b ^ 2 ≤ X a a * X b b := by
  have h := (hX.submatrix ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [psd_symm hX a b] at h
  nlinarith

omit [DecidableEq n] in
/-- A zero diagonal entry gives a zero row. -/
theorem psd_eq_zero_of_diag (hX : X.PosSemidef) {a : n} (ha : X a a = 0) (b : n) : X a b = 0 := by
  have := psd_entry_sq_le hX a b
  rw [ha, zero_mul] at this
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))

omit [DecidableEq n] in
/-- Entries are bounded by a common diagonal value. -/
theorem psd_entry_le (hX : X.PosSemidef) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ a, X a a = 0 ∨ X a a = c) (a b : n) : X a b ≤ c := by
  have h := psd_entry_sq_le hX a b
  have hle : X a a * X b b ≤ c ^ 2 := by
    rcases hc a with h0 | h0 <;> rcases hc b with h1 | h1 <;> rw [h0, h1] <;> nlinarith
  nlinarith [sq_nonneg (X a b - c), sq_nonneg (X a b + c)]

omit [DecidableEq n] in
/-- The `3 × 3` test on `e_a - e_d + e_b`. -/
theorem psd_three (hX : X.PosSemidef) (a d b : n) :
    0 ≤ X a a + X d d + X b b - 2 * X a d - 2 * X d b + 2 * X a b := by
  have h := (hX.submatrix ![a, d, b]).dotProduct_mulVec_nonneg ![1, -1, 1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.submatrix_apply, star_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  rw [psd_symm hX a d, psd_symm hX a b, psd_symm hX d b] at h
  linarith

omit [DecidableEq n] in
/-- Two entries `c` around a vertex force the third, when all entries
are `0` or `c` and the nonzero diagonal is `c`. -/
theorem psd_trans (hX : X.PosSemidef) {c : ℝ} (hc : 0 < c) (hcd : ∀ a, X a a = 0 ∨ X a a = c)
    (vals : ∀ a b, X a b = 0 ∨ X a b = c) {a d b : n}
    (had : X a d = c) (hdb : X d b = c) : X a b = c := by
  have live : ∀ {u v : n}, X u v = c → X u u = c := by
    intro u v huv
    rcases hcd u with h0 | h0
    · have := psd_eq_zero_of_diag hX h0 v; rw [huv] at this; exact absurd this hc.ne'
    · exact h0
  have haa := live had
  have hdd := live hdb
  have hbb : X b b = c := live (v := d) (by rw [psd_symm hX]; exact hdb)
  rcases vals a b with h | h
  · have := psd_three hX a d b
    rw [haa, hdd, hbb, had, hdb, h] at this
    linarith
  · exact h

end PSD

/-! ### The diamond -/

section Diamond

variable (H : Matrix n n ℂ)

/-- The phase vector `w_c = H(c, i) \bar H(c, j)`. -/
def diamW (i j c : n) : ℂ := H c i * conj (H c j)

/-- The real diamond `Δ(X)`. -/
def realDiam (X : Matrix n n ℝ) : Matrix n n ℝ :=
  fun i j => ∑ c, ∑ d, X c d * (diamW H i j c * conj (diamW H i j d)).re

variable {H}

/-- Unimodular entries. -/
def Unimodular (H : Matrix n n ℂ) : Prop := ∀ c i, conj (H c i) * H c i = 1

/-- Every diamond phase `W` has unit modulus. -/
theorem diamW_norm (hu : Unimodular H) (i j c : n) : conj (diamW H i j c) * diamW H i j c = 1 := by
  simp only [diamW, map_mul, Complex.conj_conj]
  have h1 := hu c i
  have h2 := hu c j
  linear_combination (conj (H c i) * H c i) * h2 + h1

/-- A unimodular complex number has real part at most one. -/
theorem re_le_one_of_unit {z : ℂ} (hz : conj z * z = 1) : z.re ≤ 1 := by
  have h : Complex.normSq z = 1 := by
    rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]; simpa using hz
  rw [Complex.normSq_apply] at h
  nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]

/-- A unimodular complex number with real part one is one. -/
theorem eq_one_of_re_eq_one {z : ℂ} (hz : conj z * z = 1) (hre : z.re = 1) : z = 1 := by
  have h : Complex.normSq z = 1 := by
    rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]; simpa using hz
  rw [Complex.normSq_apply, hre] at h
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him

/-- The product of a unimodular number and the conjugate of another is unimodular. -/
theorem prod_unit {z w : ℂ} (hz : conj z * z = 1) (hw : conj w * w = 1) :
    conj (z * conj w) * (z * conj w) = 1 := by
  simp only [map_mul, Complex.conj_conj]
  linear_combination (conj z * z) * hw + hz

/-- The diagonal of the real diamond is the sum of all entries of the matrix. -/
theorem diam_diag (hu : Unimodular H) (X : Matrix n n ℝ) (i : n) :
    realDiam H X i i = ∑ c, ∑ d, X c d := by
  unfold realDiam
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  have hc : diamW H i i c = 1 := by
    rw [diamW, mul_comm]; exact hu c i
  have hd : diamW H i i d = 1 := by
    rw [diamW, mul_comm]; exact hu d i
  rw [hc, hd]; simp

/-- The real diamond is symmetric. -/
theorem diam_symm (X : Matrix n n ℝ) (i j : n) : realDiam H X j i = realDiam H X i j := by
  unfold realDiam
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  have : diamW H j i c * conj (diamW H j i d) = conj (diamW H i j c * conj (diamW H i j d)) := by
    simp only [diamW, map_mul, Complex.conj_conj]; ring
  rw [this, Complex.conj_re]

/-- The real part of `w_c \bar w_d` splits into real and imaginary parts. -/
theorem re_mul_conj (z w : ℂ) : (z * conj w).re = z.re * w.re + z.im * w.im := by
  simp [Complex.mul_re]

/-- **Nonnegativity**: `Δ(X)(i, j) = uᵀXu + vᵀXv` for the real and
imaginary parts of `w`. -/
theorem diam_nonneg {X : Matrix n n ℝ} (hX : X.PosSemidef) (i j : n) : 0 ≤ realDiam H X i j := by
  have h1 := psd_quad hX (fun c => (diamW H i j c).re)
  have h2 := psd_quad hX (fun c => (diamW H i j c).im)
  have e : realDiam H X i j = ∑ c, ∑ d, (diamW H i j c).re * X c d * (diamW H i j d).re +
      ∑ c, ∑ d, (diamW H i j c).im * X c d * (diamW H i j d).im := by
    unfold realDiam
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [re_mul_conj]; ring
  rw [e]; linarith

/-- **Positive semidefiniteness**: the quadratic form is
`Σ X(c, d) |z_{cd}|²`. -/
theorem diam_posSemidef {X : Matrix n n ℝ} (nn : ∀ a b, 0 ≤ X a b) :
    (realDiam H X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, diam_symm]
  · let z : n → n → ℂ := fun c d => ∑ i, (y i : ℂ) * (H c i * conj (H d i))
    have hz : ∀ c d, (z c d * conj (z c d)).re =
        ∑ i, ∑ j, y i * y j * (diamW H i j c * conj (diamW H i j d)).re := by
      intro c d
      simp only [z, map_sum, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : (y i : ℂ) * (H c i * conj (H d i)) * conj ((y j : ℂ) * (H c j * conj (H d j))) =
          ((y i * y j : ℝ) : ℂ) * (diamW H i j c * conj (diamW H i j d)) := by
        simp only [diamW, map_mul, Complex.conj_conj, Complex.conj_ofReal]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    have key : star y ⬝ᵥ (realDiam H X *ᵥ y) =
        ∑ c, ∑ d, X c d * (z c d * conj (z c d)).re := by
      calc star y ⬝ᵥ (realDiam H X *ᵥ y)
          = ∑ i, ∑ j, ∑ c, ∑ d, X c d * (y i * y j * (diamW H i j c * conj (diamW H i j d)).re) := by
            simp only [dotProduct, Matrix.mulVec, star_trivial, realDiam, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        _ = ∑ i, ∑ c, ∑ j, ∑ d, X c d * (y i * y j * (diamW H i j c * conj (diamW H i j d)).re) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ c, ∑ i, ∑ j, ∑ d, X c d * (y i * y j * (diamW H i j c * conj (diamW H i j d)).re) :=
            Finset.sum_comm
        _ = ∑ c, ∑ i, ∑ d, ∑ j, X c d * (y i * y j * (diamW H i j c * conj (diamW H i j d)).re) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ c, ∑ d, ∑ i, ∑ j, X c d * (y i * y j * (diamW H i j c * conj (diamW H i j d)).re) :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            rw [hz, Finset.mul_sum]
            simp only [Finset.mul_sum]
    rw [key]
    refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => mul_nonneg (nn c d) ?_
    rw [Complex.mul_conj]; simp [Complex.normSq_nonneg]

/-- Orthogonal rows: `Σ_i H(c, i) \bar H(d, i) = n [c = d]`. -/
def RowOrth (H : Matrix n n ℂ) : Prop :=
  ∀ c d, ∑ i, H c i * conj (H d i) = if c = d then (Fintype.card n : ℂ) else 0

/-- Orthogonal columns: `Σ_a H(a, i) \bar H(a, j) = n [i = j]`. -/
def ColOrth (H : Matrix n n ℂ) : Prop :=
  ∀ i j, ∑ a, H a i * conj (H a j) = if i = j then (Fintype.card n : ℂ) else 0

/-- **Row sums** `n tr X`. -/
theorem diam_rowSum (hr : RowOrth H) (hu : Unimodular H) (X : Matrix n n ℝ) (i : n) :
    ∑ j, realDiam H X i j = Fintype.card n * ∑ c, X c c := by
  have e : ∀ c d, ∑ j, (diamW H i j c * conj (diamW H i j d)).re =
      if c = d then (Fintype.card n : ℝ) else 0 := by
    intro c d
    rw [← Complex.re_sum]
    have : ∑ j, diamW H i j c * conj (diamW H i j d) =
        H c i * conj (H d i) * ∑ j, H d j * conj (H c j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [diamW, map_mul, Complex.conj_conj]; ring
    rw [this, hr d c]
    by_cases h : c = d
    · subst h
      simp only [↓reduceIte, mul_comm (H c i), hu c i, one_mul]
      simp
    · simp [h, Ne.symm h]
  unfold realDiam
  calc ∑ j, ∑ c, ∑ d, X c d * (diamW H i j c * conj (diamW H i j d)).re
      = ∑ c, ∑ j, ∑ d, X c d * (diamW H i j c * conj (diamW H i j d)).re := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ j, X c d * (diamW H i j c * conj (diamW H i j d)).re :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, X c d * (if c = d then (Fintype.card n : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, e]
    _ = _ := by simp [Finset.mul_sum, mul_comm]

/-- The vector `v_{ab}(i) = H(a, i) \bar H(b, i)`. -/
def diamV (H : Matrix n n ℂ) (a b i : n) : ℂ := H a i * conj (H b i)

/-- Products of diamond phases `W` and `V` satisfy the exchange identity. -/
theorem diamW_mul_conj (i j a b : n) :
    diamW H i j a * conj (diamW H i j b) = diamV H a b i * conj (diamV H a b j) := by
  simp only [diamW, diamV, map_mul, Complex.conj_conj]; ring

/-- Every diamond phase `V` has unit modulus. -/
theorem diamV_unit (hu : Unimodular H) (a b i : n) : conj (diamV H a b i) * diamV H a b i = 1 := by
  simp only [diamV, map_mul, Complex.conj_conj]
  linear_combination (conj (H a i) * H a i) * hu b i + hu a i

/-- Column orthogonality restricted to a set: `Σ_a |Σ_{j ∈ S} v_{ab}(j)|² = n |S|`. -/
theorem sum_normSq_diamV (hu : Unimodular H) (hc : ColOrth H) (b : n) (S : Finset n) :
    ∑ a, Complex.normSq (∑ j ∈ S, diamV H a b j) = Fintype.card n * S.card := by
  have hC : ∑ a, (∑ j ∈ S, diamV H a b j) * conj (∑ j ∈ S, diamV H a b j) =
      (Fintype.card n * S.card : ℂ) := by
    simp only [map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    calc ∑ j ∈ S, ∑ a, ∑ j' ∈ S, diamV H a b j * conj (diamV H a b j')
        = ∑ j ∈ S, ∑ j' ∈ S, ∑ a, diamV H a b j * conj (diamV H a b j') :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j ∈ S, ∑ j' ∈ S, conj (H b j) * H b j' * (if j = j' then (Fintype.card n : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [← hc j j', Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [diamV, map_mul, Complex.conj_conj]; ring
      _ = ∑ j ∈ S, (Fintype.card n : ℂ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hj, ↓reduceIte]
          rw [hu b j, one_mul]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_conj] at this
  simpa using this

/-- **(Lemma 9.7), flatness**: if the nonzero diagonal entries of a
nonnegative positive semidefinite `X` are one number and its diamond is a
scaled idempotent, so is `X`. -/
theorem flat_of_diam_flat (hu : Unimodular H) (hr : RowOrth H) (hcol : ColOrth H)
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (nn : ∀ a b, 0 ≤ X a b) {c0 : ℝ} (hc0 : 0 < c0)
    (hcd : ∀ a, X a a = 0 ∨ X a a = c0) {a0 : n} (ha0 : X a0 a0 ≠ 0) {lam : ℝ}
    (hflat : realDiam H X * realDiam H X = lam • realDiam H X) :
    ∃ s : ℝ, X * X = s • X := by
  classical
  set D := realDiam H X with hD
  set σ := ∑ c, ∑ d, X c d with hσdef
  set τ := ∑ c, X c c with hτdef
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hN : 0 < N := by
    have : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨a0⟩
    rw [hNdef]; exact_mod_cast this
  have hdiagX : ∀ a, 0 ≤ X a a := fun a => nn a a
  have hτ : 0 < τ := by
    have : X a0 a0 ≤ τ := Finset.single_le_sum (fun a _ => hdiagX a) (Finset.mem_univ a0)
    have h0 : 0 < X a0 a0 := lt_of_le_of_ne (hdiagX a0) (Ne.symm ha0)
    linarith
  have hDpsd : D.PosSemidef := diam_posSemidef nn
  have hDnn : ∀ i j, 0 ≤ D i j := fun i j => diam_nonneg hX i j
  have hDdiag : ∀ i, D i i = σ := fun i => diam_diag hu X i
  have hDrow : ∀ i, ∑ j, D i j = N * τ := fun i => diam_rowSum hr hu X i
  have hDsymm : ∀ i j, D j i = D i j := fun i j => diam_symm X i j
  have hσ0 : 0 ≤ σ := by rw [← hDdiag a0]; exact hDnn _ _
  -- the eigenvalue of the all-ones vector
  have hlam : lam = N * τ := by
    have e1 : ∑ j, (D * D) a0 j = (N * τ) * (N * τ) := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hDrow, ← Finset.sum_mul, hDrow]
    have e2 : ∑ j, (D * D) a0 j = lam * (N * τ) := by
      rw [hflat]; simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hDrow]
    have hNτ : N * τ ≠ 0 := (mul_pos hN hτ).ne'
    exact mul_right_cancel₀ hNτ (e2.symm.trans e1)
  -- the entries of a flat diamond are `0` or `σ`
  have hDle : ∀ i j, D i j ≤ σ := fun i j =>
    psd_entry_le hDpsd hσ0 (fun a => Or.inr (hDdiag a)) i j
  have hvals : ∀ i j, D i j = 0 ∨ D i j = σ := by
    intro i
    have hsq : ∑ k, D i k * (σ - D i k) = 0 := by
      have e := congrFun (congrFun hflat i) i
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hDdiag] at e
      have e' : ∑ k, D i k * D i k = lam * σ := by
        rw [← e]; exact Finset.sum_congr rfl fun k _ => by rw [hDsymm i k]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hDrow, e', hlam]
      ring
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_nonneg (hDnn i k) (sub_nonneg.mpr (hDle i k)))).mp hsq
    intro j
    rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- a full entry forces equal phases on the support of `X`
  have hphase : ∀ i j, D i j = σ → ∀ a b, X a b ≠ 0 → diamV H a b i = diamV H a b j := by
    intro i j hij a b hab
    have hzero : ∑ c, ∑ d, X c d * (1 - (diamW H i j c * conj (diamW H i j d)).re) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [← hσdef]
      have : D i j = ∑ c, ∑ d, X c d * (diamW H i j c * conj (diamW H i j d)).re := rfl
      rw [← this, hij, sub_self]
    have hle1 : ∀ c d, (diamW H i j c * conj (diamW H i j d)).re ≤ 1 := fun c d =>
      re_le_one_of_unit (prod_unit (diamW_norm hu i j c) (diamW_norm hu i j d))
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg fun d _ =>
      mul_nonneg (nn c d) (sub_nonneg.mpr (hle1 c d)))).mp hzero a (Finset.mem_univ a)
    have hab' := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ =>
      mul_nonneg (nn a d) (sub_nonneg.mpr (hle1 a d)))).mp hinner b (Finset.mem_univ b)
    have hre : (diamW H i j a * conj (diamW H i j b)).re = 1 := by
      rcases mul_eq_zero.mp hab' with h | h
      · exact absurd h hab
      · linarith
    have h1 := eq_one_of_re_eq_one (prod_unit (diamW_norm hu i j a) (diamW_norm hu i j b)) hre
    rw [diamW_mul_conj] at h1
    have hu' := diamV_unit hu a b j
    calc diamV H a b i = diamV H a b i * conj (diamV H a b j) * diamV H a b j := by
          rw [mul_assoc, hu', mul_one]
      _ = diamV H a b j := by rw [h1, one_mul]
  -- the full set of the row `a0`
  set S := Finset.univ.filter fun j => D a0 j = σ with hS
  have hSrow : σ * S.card = N * τ := by
    rw [← hDrow a0, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => D a0 j = σ)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ D a0 j = σ), D a0 j = 0 :=
      Finset.sum_eq_zero fun j hj => ((hvals a0 j).resolve_right (Finset.mem_filter.mp hj).2)
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]; simp
  have hσpos : 0 < σ := by
    rcases hσ0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hSrow; nlinarith [mul_pos hN hτ]
  set e : ℝ := (S.card : ℝ) with he
  have hepos : 0 < e := by
    have : σ * e = N * τ := hSrow
    nlinarith [mul_pos hN hτ]
  -- the support of a column
  set R : n → Finset n := fun b => Finset.univ.filter fun a => X a b ≠ 0 with hR
  have hRbound : ∀ b, ((R b).card : ℝ) * e ≤ N := by
    intro b
    have htot := sum_normSq_diamV hu hcol b S
    have hon : ∀ a ∈ R b, Complex.normSq (∑ j ∈ S, diamV H a b j) = e ^ 2 := by
      intro a ha
      have hab : X a b ≠ 0 := (Finset.mem_filter.mp ha).2
      have hconst : ∑ j ∈ S, diamV H a b j = e * diamV H a b a0 := by
        rw [he, Complex.ofReal_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun j hj => ?_
        exact (hphase a0 j (Finset.mem_filter.mp hj).2 a b hab).symm
      rw [hconst, Complex.normSq_mul, Complex.normSq_ofReal]
      have h1 : Complex.normSq (diamV H a b a0) = 1 := by
        rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self]
        simpa using diamV_unit hu a b a0
      rw [h1]; ring
    have hsub : ∑ a ∈ R b, Complex.normSq (∑ j ∈ S, diamV H a b j) ≤
        ∑ a, Complex.normSq (∑ j ∈ S, diamV H a b j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun a _ _ => Complex.normSq_nonneg _)
    rw [Finset.sum_congr rfl hon, Finset.sum_const, nsmul_eq_mul, htot] at hsub
    have : ((R b).card : ℝ) * e * e ≤ N * e := by rw [← he] at hsub; nlinarith
    exact le_of_mul_le_mul_right this hepos
  have hXle : ∀ a b, X a b ≤ c0 := psd_entry_le hX hc0.le hcd
  have hcolzero : ∀ b, X b b = 0 → ∀ a, X a b = 0 := fun b hb a => by
    rw [← psd_symm hX]; exact psd_eq_zero_of_diag hX hb a
  have hcolle : ∀ b, ∑ a, X a b ≤ c0 * (R b).card := by
    intro b
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => X a b ≠ 0)]
    have h2 : ∑ a ∈ Finset.univ.filter (fun a => ¬ X a b ≠ 0), X a b = 0 :=
      Finset.sum_eq_zero fun a ha => not_not.mp (Finset.mem_filter.mp ha).2
    rw [h2, add_zero, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => hXle a b
  -- the column inequality is an equality
  have hfg : ∀ b, (∑ a, X a b) * e ≤ N * X b b := by
    intro b
    rcases hcd b with h0 | h0
    · rw [Finset.sum_eq_zero fun a _ => hcolzero b h0 a, h0]; simp
    · rw [h0]
      calc (∑ a, X a b) * e ≤ c0 * (R b).card * e := mul_le_mul_of_nonneg_right (hcolle b) hepos.le
        _ = c0 * ((R b).card * e) := by ring
        _ ≤ c0 * N := mul_le_mul_of_nonneg_left (hRbound b) hc0.le
        _ = N * c0 := by ring
  have hsum : ∑ b, (∑ a, X a b) * e = ∑ b, N * X b b := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm, ← hσdef, ← hτdef]
    linarith [hSrow]
  have hfg_eq := (Finset.sum_eq_sum_iff_of_le fun b _ => hfg b).mp hsum
  -- consequences on live columns
  have hlive : ∀ b, X b b = c0 → (∑ a, X a b) = c0 * (R b).card ∧ ((R b).card : ℝ) * e = N := by
    intro b hb
    have h1 := hfg_eq b (Finset.mem_univ b)
    rw [hb] at h1
    have h2 := hcolle b
    have h3 := hRbound b
    have key : c0 * N ≤ c0 * ((R b).card * e) := by
      calc c0 * N = (∑ a, X a b) * e := by rw [h1]; ring
        _ ≤ c0 * (R b).card * e := mul_le_mul_of_nonneg_right h2 hepos.le
        _ = _ := by ring
    have h4 : ((R b).card : ℝ) * e = N := le_antisymm h3 (le_of_mul_le_mul_left key hc0)
    refine ⟨?_, h4⟩
    have : (∑ a, X a b) * e = c0 * (R b).card * e := by rw [h1, mul_assoc, h4]; ring
    exact mul_right_cancel₀ hepos.ne' this
  have hvalsX : ∀ a b, X a b = 0 ∨ X a b = c0 := by
    intro a b
    by_cases hab : X a b = 0
    · exact Or.inl hab
    right
    have hb : X b b = c0 := by
      rcases hcd b with h0 | h0
      · exact absurd (hcolzero b h0 a) hab
      · exact h0
    have heq := (hlive b hb).1
    have hzero : ∑ a ∈ R b, (c0 - X a b) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have : ∑ a ∈ R b, X a b = ∑ a, X a b := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => X a b ≠ 0)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun a => ¬ X a b ≠ 0))
          fun a ha => not_not.mp (Finset.mem_filter.mp ha).2, add_zero]
      rw [this, heq]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sub_nonneg.mpr (hXle a b)).mp hzero a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
    linarith
  -- the block form
  refine ⟨c0 * N / e, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rcases hvalsX a b with hab | hab
  · rw [hab, mul_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    rcases hvalsX a d with h1 | h1
    · rw [h1, zero_mul]
    rcases hvalsX d b with h2 | h2
    · rw [h2, mul_zero]
    have := psd_trans hX hc0 hcd hvalsX h1 h2
    rw [hab] at this; exact absurd this.symm hc0.ne'
  · have hb : X b b = c0 := by
      rcases hcd b with h0 | h0
      · rw [hcolzero b h0 a] at hab; exact absurd hab.symm hc0.ne'
      · exact h0
    have hterm : ∀ d, X a d * X d b = if X d b ≠ 0 then c0 * c0 else 0 := by
      intro d
      rcases hvalsX d b with h2 | h2
      · rw [h2]; simp
      · have hbd : X b d = c0 := by rw [psd_symm hX]; exact h2
        have h1 := psd_trans hX hc0 hcd hvalsX hab hbd
        rw [h1, h2]; simp [hc0.ne']
    rw [Finset.sum_congr rfl fun d _ => hterm d, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, hab]
    have h4 := (hlive b hb).2
    change ((R b).card : ℝ) * (c0 * c0) = c0 * N / e * c0
    rw [← h4]
    field_simp

end Diamond

end SymPlGH.Hardness.Ordinary
