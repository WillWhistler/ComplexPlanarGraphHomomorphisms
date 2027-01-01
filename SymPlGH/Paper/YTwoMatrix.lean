module

public import SymPlGH.Paper.SliceMatrixFacts
public import SymPlGH.Hardness.Ordinary.Channel.TopBTwo

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matrix `Y₂` (Lemma 33.2)

For a symmetric Hadamard matrix `U` with an arbitrary diagonal, the matrix
`Y₂(U)` (the library's `bTwo`) is real and symmetric, its entries are positive
and at most `1`, its diagonal entries are `1`, and it is positive
semidefinite. For the Hadamard factor with unit diagonal, `Y₂` is an exact
adjoinable class matrix, that is, a positive multiple of an even gadget value.

The proof gauges `U` to unit diagonal by square roots of its diagonal entries;
`Y₂` does not change (`bTwo_gauge`, Lemma 33.3).
-/

noncomputable section

namespace SymPlGH.Paper.YTwoMatrix

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators Matrix ComplexConjugate

set_option linter.unusedSectionVars false

local notation "gaugeM" => SymPlGH.Hardness.Ordinary.Channel.gauge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A symmetric Hadamard matrix is, after signs `γ_a` of absolute value one,
a symmetric Hadamard matrix with unit diagonal. -/
theorem exists_unit_gauge {U : Matrix ι ι ℂ} (hU : U.IsHadamard) (symm : ∀ a b, U a b = U b a) :
    ∃ g : ι → ℂ, (∀ a, star (g a) * g a = 1) ∧ (gaugeM 1 g U).IsHadamard ∧
      (∀ a b, gaugeM 1 g U a b = gaugeM 1 g U b a) ∧ (∀ a, gaugeM 1 g U a a = 1) := by
  let g : ι → ℂ := fun x => (star (U x x)) ^ ((2 : ℕ)⁻¹ : ℂ)
  have gsq (x : ι) : g x * g x = star (U x x) := by
    have h := Complex.cpow_nat_inv_pow (star (U x x)) (n := 2) two_ne_zero
    rw [pow_two] at h
    exact h
  have unitU (x y : ι) : star (U x y) * U x y = 1 :=
    Unitary.star_mul_self_of_mem (hU.apply_mem x y)
  have hg (x : ι) : star (g x) * g x = 1 := by
    have n1 : Complex.normSq (g x) * Complex.normSq (g x) = 1 := by
      rw [← map_mul, gsq x]
      have h := congrArg Complex.normSq (unitU x x)
      rw [map_mul, map_one, Complex.star_def, Complex.normSq_conj] at h
      have h' : Complex.normSq (U x x) = 1 := by nlinarith [Complex.normSq_nonneg (U x x)]
      rw [Complex.star_def, Complex.normSq_conj, h']
    have n2 : Complex.normSq (g x) = 1 := by nlinarith [Complex.normSq_nonneg (g x)]
    rw [mul_comm]
    change g x * (starRingEnd ℂ) (g x) = 1
    rw [Complex.mul_conj, n2, Complex.ofReal_one]
  have hk : star (1 : ℂ) * 1 = 1 := by simp
  refine ⟨g, hg, SliceFacts.isHadamard_gauge hU hk hg, fun x y => ?_, fun x => ?_⟩
  · simp only [SliceFacts.channelGauge_apply, symm x y]
    ring
  · simp only [SliceFacts.channelGauge_apply, one_mul]
    rw [mul_assoc, mul_comm (U x x), ← mul_assoc, gsq x, unitU x x]

theorem bWord_swap (H : Matrix ι ι ℂ) (a b : ι) : bWord H b a = star (bWord H a b) := by
  simp only [bWord, star_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [star_mul', star_star, mul_comm]

theorem bTwo_swap (H : Matrix ι ι ℂ) (a b : ι) : bTwo H b a = star (bTwo H a b) := by
  rw [bTwo, bTwo, bWord_swap, star_mul']
  congr 1
  simp [star_pow]

/-- **Lemma 33.2** (the matrix `Y₂`). Let `U` be a symmetric Hadamard matrix,
with any diagonal. Then `Y₂(U)` is real and symmetric, its entries are
positive and at most `1`, its diagonal entries are `1`, and it is positive
semidefinite. For the Hadamard factor `L.core` with unit diagonal, `Y₂` is an
exact adjoinable class matrix: a positive multiple of an even gadget value,
in particular insertable. -/
theorem lemma_33_2 :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ), U.IsHadamard →
      (∀ a b, U a b = U b a) →
      (∀ a b, ((bTwoRe U a b : ℝ) : ℂ) = bTwo U a b) ∧
      (bTwoRe U).IsSymm ∧
      (∀ a b, 0 < bTwoRe U a b ∧ bTwoRe U a b ≤ 1) ∧
      (∀ a, bTwoRe U a a = 1) ∧
      (bTwoRe U).PosSemidef) ∧
    (∀ {q : ℕ} {P : Presentation q} (L : OrdLift P),
      (∀ a, L.core a a = 1) → ExactAdjoinable L (bTwoRe L.core)) := by
  refine ⟨fun {ι} _ _ U hU symm => ?_, fun L hdiag => exactAdjoinable_bTwoRe L hdiag⟩
  obtain ⟨g, hg, hG, symmG, diagG⟩ := exists_unit_gauge hU symm
  have hk : star (1 : ℂ) * 1 = 1 := by simp
  have eq (a b : ι) : bTwo U a b = bTwo (gaugeM 1 g U) a b := (bTwo_gauge hk hg U a b).symm
  have coe (a b : ι) : ((bTwoRe U a b : ℝ) : ℂ) = bTwo U a b := by
    simp only [bTwoRe, Matrix.of_apply, eq]
    exact bTwo_re hG symmG diagG a b
  have pos (a b : ι) : 0 < bTwoRe U a b := by
    obtain ⟨r, hr, h⟩ := bTwo_pos_general hG symmG diagG a b
    simp only [bTwoRe, Matrix.of_apply, eq, h, Complex.ofReal_re]; exact hr
  have self (a : ι) : bTwoRe U a a = 1 := by
    simp [bTwoRe, eq, bTwo_self_general hG symmG diagG a]
  have issymm : (bTwoRe U).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, bTwoRe, Matrix.of_apply, bTwo_swap U b a,
      Complex.star_def, Complex.conj_re]
  have psd : (bTwoRe U).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact issymm
    · have h := bTwo_quad_nonneg U v
      have e : star v ⬝ᵥ (bTwoRe U *ᵥ v) = (∑ a, ∑ b, (v a : ℂ) * bTwo U a b * v b).re := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← coe a b]
        rw [show (v a : ℂ) * (bTwoRe U a b : ℂ) * (v b : ℂ) = ((v a * bTwoRe U a b * v b : ℝ) : ℂ)
          by push_cast; ring, Complex.ofReal_re]
        ring
      rw [e]; exact h
  have le (a b : ι) : bTwoRe U a b ≤ 1 := by
    have h := psd_entry_sq_le psd a b
    rw [self, self, mul_one] at h
    nlinarith [pos a b]
  exact ⟨coe, issymm, fun a b => ⟨pos a b, le a b⟩, self, psd⟩

end SymPlGH.Paper.YTwoMatrix
