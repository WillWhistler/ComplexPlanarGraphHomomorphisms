module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# A self-adjoint idempotent of trace one is `φφ^*`

* `rankOne_of_proj_trace_one`: a self-adjoint idempotent matrix `p` of trace one, commuting with a parity
  (`P p P = p`), is `φφ^*` for a unit vector `φ` whose entries are all of one parity.

Paper: Lemma 15.76 (the scalar and the vector of the arcs).
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix ComplexOrder

theorem zmod2_eq_of_sign_mul {x y : ZMod 2} (h : (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val = 1) : x = y := by
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  have h0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hc x with rfl | rfl <;> rcases hc y with rfl | rfl
  · rfl
  · rw [h0, h1] at h; norm_num at h
  · rw [h0, h1] at h; norm_num at h
  · rfl

/-- **A self-adjoint idempotent of trace one commuting with a parity is `φφ^*`** for a unit vector `φ` of definite
parity. -/
theorem rankOne_of_proj_trace_one {S : Type} [Fintype S] [DecidableEq S] (par : S → ZMod 2) (p : Matrix S S ℂ)
    (hh : pᴴ = p) (hi : p * p = p) (ht : p.trace = 1) (hpar : parityOpS par * p * parityOpS par = p) :
    ∃ φ : S → ℂ, star φ ⬝ᵥ φ = 1 ∧ (∃ a : ZMod 2, ∀ s, φ s ≠ 0 → par s = a) ∧ p = Matrix.vecMulVec φ (star φ) := by
  -- the diagonal entries are the squared norms of the columns
  have hdiag : ∀ s, p s s = ∑ t, star (p t s) * p t s := by
    intro s
    have h := congrFun (congrFun hi s) s
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : p s t = star (p t s) := by
      have := congrFun (congrFun hh s) t
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    rw [this]
  have hre : ∀ s, (p s s).im = 0 ∧ 0 ≤ (p s s).re := by
    intro s
    rw [hdiag s]
    constructor
    · rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun t _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp [Complex.normSq_nonneg]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, p s₀ s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : p.trace = 0 := Finset.sum_eq_zero fun s _ => hall s
    rw [h0] at ht
    exact zero_ne_one ht
  set a : ℝ := (p s₀ s₀).re with ha
  have haC : (a : ℂ) = p s₀ s₀ := by
    apply Complex.ext
    · simp [ha]
    · simp [(hre s₀).1]
  have hapos : 0 < a := by
    rcases (hre s₀).2.lt_or_eq with h | h
    · exact h
    · exfalso; apply hs₀; rw [← haC, show a = 0 from h.symm]; simp
  set r : ℝ := Real.sqrt a with hr
  have hrpos : 0 < r := Real.sqrt_pos.mpr hapos
  have hr2 : (r : ℂ) * r = p s₀ s₀ := by
    rw [← haC, ← Complex.ofReal_mul, Real.mul_self_sqrt hapos.le]
  set φ : S → ℂ := fun t => (r : ℂ)⁻¹ * p t s₀ with hφ
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
  have hnorm : star φ ⬝ᵥ φ = 1 := by
    simp only [dotProduct, hφ, Pi.star_apply, star_mul', ← Complex.ofReal_inv, Complex.star_def,
      Complex.conj_ofReal]
    have : ∑ x, (r : ℂ)⁻¹ * (starRingEnd ℂ) (p x s₀) * ((r : ℂ)⁻¹ * p x s₀) =
        ((r : ℂ) * r)⁻¹ * ∑ x, star (p x s₀) * p x s₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def]
      field_simp
    rw [Complex.ofReal_inv, this, ← hdiag, hr2, inv_mul_cancel₀ hs₀]
  -- `p φ = φ` and `φ^* p = φ^*`
  have hpφ : p *ᵥ φ = φ := by
    funext t
    have h := congrFun (congrFun hi t) s₀
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mulVec, dotProduct, hφ]
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hEij : ∀ i j, Matrix.vecMulVec φ (star φ) i j = φ i * star (φ j) := fun i j => rfl
  have hpE : p * Matrix.vecMulVec φ (star φ) = Matrix.vecMulVec φ (star φ) := by
    ext i j
    rw [Matrix.mul_apply, hEij]
    simp only [hEij, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    exact congrFun hpφ i
  have hφp : ∀ j, ∑ t, star (φ t) * p t j = star (φ j) := by
    intro j
    have h := congrArg star (congrFun hpφ j)
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun t _ => ?_
    have : star (p j t) = p t j := by
      have := congrFun (congrFun hh t) j
      rw [Matrix.conjTranspose_apply] at this
      exact this
    rw [this, mul_comm]
  have hEp : Matrix.vecMulVec φ (star φ) * p = Matrix.vecMulVec φ (star φ) := by
    ext i j
    rw [Matrix.mul_apply, hEij]
    simp only [hEij, mul_assoc, ← Finset.mul_sum]
    rw [hφp j]
  have hEE : Matrix.vecMulVec φ (star φ) * Matrix.vecMulVec φ (star φ) = Matrix.vecMulVec φ (star φ) := by
    ext i j
    rw [Matrix.mul_apply, hEij]
    simp only [hEij]
    have : ∑ t, φ i * star (φ t) * (φ t * star (φ j)) = φ i * (star φ ⬝ᵥ φ) * star (φ j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [this, hnorm, mul_one]
  have hEh : (Matrix.vecMulVec φ (star φ))ᴴ = Matrix.vecMulVec φ (star φ) := by
    ext i j
    rw [Matrix.conjTranspose_apply, hEij, hEij, star_mul', star_star, mul_comm]
  have htrE : (Matrix.vecMulVec φ (star φ)).trace = 1 := by
    rw [← hnorm]
    simp only [Matrix.trace, Matrix.diag, hEij, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  set q := p - Matrix.vecMulVec φ (star φ) with hq
  have hqq : q * q = q := by
    rw [hq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hi, hpE, hEp, hEE]
    abel
  have hqh : qᴴ = q := by rw [hq, Matrix.conjTranspose_sub, hh, hEh]
  have hqt : q.trace = 0 := by rw [hq, Matrix.trace_sub, ht, htrE, sub_self]
  have hq0 : q = 0 := by
    have h : (qᴴ * q).trace = 0 := by rw [hqh, hqq, hqt]
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h
  refine ⟨φ, hnorm, ⟨par s₀, fun t ht' => ?_⟩, (sub_eq_zero.mp hq0)⟩
  have hpt : p t s₀ ≠ 0 := by
    intro h0; apply ht'; simp [hφ, h0]
  have e := congrFun (congrFun hpar t) s₀
  simp only [parityOpS, Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have e' : ((-1 : ℂ) ^ (par t).val * (-1 : ℂ) ^ (par s₀).val) * p t s₀ = 1 * p t s₀ := by
    linear_combination e
  exact zmod2_eq_of_sign_mul (mul_right_cancel₀ hpt e')

end SymPlGH.Paper.Section15Steps
