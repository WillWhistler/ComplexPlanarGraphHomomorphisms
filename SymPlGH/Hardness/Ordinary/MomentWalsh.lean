module

public import SymPlGH.Hardness.Ordinary.MomentQuad
public import SymPlGH.Hardness.Ordinary.Chart.Walsh
public import SymPlGH.Hardness.Ordinary.Chart.CubeTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# Characters of the cube, the Ising product and its quadratic form

See Section 37. The active block of the selected pump is the
Ising product `T(x, y) = ∏_c (x_c = y_c ? 1 : ρ_c)` with `0 < ρ_c < 1`.

* `Moments.ising_eq_walsh`: `T = 2^{-e} Σ_a λ_a χ_a χ_aᵀ` with
  `λ_a = ∏_c (1 ± ρ_c) > 0`;
* `Moments.isingForm_pos`: the form `Σ_{x,y} ū_x T(x,y) u_y` is a positive
  real for `u ≠ 0`;
* `Moments.const_of_isingForm_eq`: for a unimodular `u`, if the form equals
  the sum of all entries of `T` then `u` is constant. This is the step
  "equality is the top Rayleigh quotient ... simple Perron line" of the
  text, proved by the triangle inequality: the entries of `T` are positive,
  so every `ū_x u_y` has real part one.
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary
open scoped BigOperators ComplexConjugate

variable {e : ℕ}

open SymPlGH.Hardness.Ordinary.Chart

/-- The sign of a sum of bits is the product of the signs. -/
alias bitSign_sum := SymPlGH.Hardness.Ordinary.Chart.bitSign_sum

/-- A Walsh character is the product of the coordinate signs. -/
theorem walsh_eq_prod (a x : Cube e) : walsh a x = ∏ c, bitSign (a c * x c) := bitSign_sum _ _

/-- Walsh characters are real. -/
theorem conj_walsh (a x : Cube e) : conj (walsh a x) = walsh a x := star_walsh a x

/-- The Ising product `∏_c (x_c = y_c ? 1 : ρ_c)`. -/
def ising (ρ : Fin e → ℝ) (x y : Cube e) : ℝ := ∏ c, if x c = y c then 1 else ρ c

/-- Its Walsh eigenvalue `∏_c (1 + (-1)^{a_c} ρ_c)`. -/
def isingEig (ρ : Fin e → ℝ) (a : Cube e) : ℝ := ∏ c, (1 + (if a c = 0 then 1 else -1) * ρ c)

/-- The Ising matrix is diagonal in the Walsh basis with eigenvalues `isingEig`. -/
theorem ising_eq_walsh (ρ : Fin e → ℝ) (x y : Cube e) :
    (ising ρ x y : ℂ) = ((2 : ℂ) ^ e)⁻¹ * ∑ a, (isingEig ρ a : ℂ) * walsh a x * walsh a y := by
  have key : ∀ (r : ℝ) (s t : ZMod 2), ((if s = t then 1 else r : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ * ∑ b : ZMod 2, ((1 + (if b = 0 then 1 else -1) * r : ℝ) : ℂ) * bitSign (b * s) *
        bitSign (b * t) := by
    intro r s t
    rw [Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) (fun b hb => by
      rcases zmod2_cases b with h | h; exact absurd h hb.1; exact absurd h hb.2)]
    rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
      simp [bitSign_zero, bitSign_one] <;> ring
  have hR : ∀ a, (isingEig ρ a : ℂ) * walsh a x * walsh a y =
      ∏ c, ((1 + (if a c = 0 then 1 else -1) * ρ c : ℝ) : ℂ) * bitSign (a c * x c) * bitSign (a c * y c) := by
    intro a
    simp only [isingEig, walsh_eq_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp only [hR]
  rw [← Fintype.prod_sum (fun c b => ((1 + (if b = 0 then 1 else -1) * ρ c : ℝ) : ℂ) *
    bitSign (b * x c) * bitSign (b * y c))]
  simp only [ising, Complex.ofReal_prod, key]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- For parameters in `(0, 1)`, every Ising eigenvalue is positive. -/
theorem isingEig_pos {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1) (a : Cube e) :
    0 < isingEig ρ a := by
  refine Finset.prod_pos fun c _ => ?_
  have := h0 c; have := h1 c
  split_ifs <;> linarith

/-- For positive parameters, every Ising entry is positive. -/
theorem ising_pos {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) (x y : Cube e) : 0 < ising ρ x y :=
  Finset.prod_pos fun c _ => by split_ifs; exact one_pos; exact h0 c

/-- The quadratic form `Σ_{x,y} ū_x T(x,y) u_y`. -/
def isingForm (ρ : Fin e → ℝ) (u : Cube e → ℂ) : ℂ :=
  ∑ x, ∑ y, conj (u x) * (ising ρ x y : ℂ) * u y

/-- The Ising form is the weighted sum of the squared Walsh coefficients. -/
theorem isingForm_eq (ρ : Fin e → ℝ) (u : Cube e → ℂ) :
    isingForm ρ u = ((2 : ℂ) ^ e)⁻¹ *
      ∑ a, (isingEig ρ a : ℂ) * (conj (wcoef u a) * wcoef u a) := by
  set F : Cube e → Cube e → Cube e → ℂ := fun a x y =>
    ((2 : ℂ) ^ e)⁻¹ * (isingEig ρ a : ℂ) * (conj (u x) * walsh a x) * (walsh a y * u y)
  have hL : isingForm ρ u = ∑ x, ∑ y, ∑ a, F a x y := by
    unfold isingForm
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [ising_eq_walsh, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by simp only [F]; ring
  have hR : ((2 : ℂ) ^ e)⁻¹ * ∑ a, (isingEig ρ a : ℂ) * (conj (wcoef u a) * wcoef u a) =
      ∑ a, ∑ x, ∑ y, F a x y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [wcoef, map_sum, map_mul, conj_walsh, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [F]; ring
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ a, F a x y = ∑ x, ∑ a, ∑ y, F a x y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ y, F a x y := Finset.sum_comm

/-- A function with all Walsh coefficients zero is zero. -/
theorem eq_zero_of_wcoef (u : Cube e → ℂ) (h : ∀ a, wcoef u a = 0) : u = 0 := by
  funext y
  rw [walsh_inversion u y]
  simp [h]

/-- The Ising form is a positive real at every nonzero vector. -/
theorem isingForm_pos {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) (h1 : ∀ c, ρ c < 1) {u : Cube e → ℂ}
    (hu : u ≠ 0) : ∃ r : ℝ, 0 < r ∧ isingForm ρ u = r := by
  refine ⟨((2 : ℝ) ^ e)⁻¹ * ∑ a, isingEig ρ a * Complex.normSq (wcoef u a), ?_, ?_⟩
  · refine mul_pos (by positivity) ?_
    obtain ⟨a, ha⟩ : ∃ a, wcoef u a ≠ 0 := by
      by_contra h; push Not at h; exact hu (eq_zero_of_wcoef u h)
    exact Finset.sum_pos' (fun b _ => mul_nonneg (isingEig_pos h0 h1 b).le (Complex.normSq_nonneg _))
      ⟨a, Finset.mem_univ a, mul_pos (isingEig_pos h0 h1 a) (Complex.normSq_pos.mpr ha)⟩
  · rw [isingForm_eq]
    push_cast
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]

/-- **Lemma 37.4**, the comparison step: a unimodular vector whose Ising form
equals the sum of all entries is constant. -/
theorem const_of_isingForm_eq {ρ : Fin e → ℝ} (h0 : ∀ c, 0 < ρ c) {u : Cube e → ℂ}
    (hu : ∀ x, conj (u x) * u x = 1)
    (h : isingForm ρ u = ((∑ x, ∑ y, ising ρ x y : ℝ) : ℂ)) : ∀ x y, u x = u y := by
  set w : Cube e → Cube e → ℂ := fun x y => conj (u x) * u y
  have hw : ∀ x y, Complex.normSq (w x y) = 1 := by
    intro x y
    simp only [w, map_mul, Complex.normSq_conj]
    have hx : Complex.normSq (u x) = 1 := by
      have := congrArg Complex.re (hu x)
      rw [← Complex.normSq_eq_conj_mul_self] at this
      simpa using this
    have hy : Complex.normSq (u y) = 1 := by
      have := congrArg Complex.re (hu y)
      rw [← Complex.normSq_eq_conj_mul_self] at this
      simpa using this
    rw [hx, hy, one_mul]
  have hre : ∀ x y, (w x y).re ≤ 1 := by
    intro x y
    have h1 := hw x y
    rw [Complex.normSq_apply] at h1
    nlinarith [sq_nonneg (w x y).im, sq_nonneg ((w x y).re - 1)]
  have hsum : ∑ x, ∑ y, ising ρ x y * (1 - (w x y).re) = 0 := by
    have := congrArg Complex.re h
    simp only [isingForm, Complex.re_sum, Complex.ofReal_re] at this
    have e1 : ∀ x y, (conj (u x) * (ising ρ x y : ℂ) * u y).re = ising ρ x y * (w x y).re := by
      intro x y
      simp only [w]
      rw [show conj (u x) * (ising ρ x y : ℂ) * u y = (ising ρ x y : ℂ) * (conj (u x) * u y) by ring,
        Complex.re_ofReal_mul]
    simp only [e1] at this
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, this, sub_self]
  have hnn : ∀ x y, 0 ≤ ising ρ x y * (1 - (w x y).re) := fun x y =>
    mul_nonneg (ising_pos h0 x y).le (by linarith [hre x y])
  have hzero : ∀ x y, ising ρ x y * (1 - (w x y).re) = 0 := by
    intro x y
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => hnn x y).mp hsum x (Finset.mem_univ x)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).mp h1 y (Finset.mem_univ y)
  intro x y
  have hr : (w x y).re = 1 := by
    have := hzero x y
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (ising_pos h0 x y).ne'
    · linarith
  have him : (w x y).im = 0 := by
    have h1 := hw x y
    rw [Complex.normSq_apply, hr] at h1
    nlinarith [sq_nonneg (w x y).im]
  have hw1 : w x y = 1 := Complex.ext hr him
  have : u x * (conj (u x) * u y) = u x := by rw [show conj (u x) * u y = w x y from rfl, hw1, mul_one]
  rw [← mul_assoc, mul_comm (u x), hu x, one_mul] at this
  exact this.symm

end SymPlGH.Hardness.Ordinary.Moments
