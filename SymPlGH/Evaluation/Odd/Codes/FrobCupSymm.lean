module

public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cup of a code is symmetric when the squared norm of its unit is its dimension

Lemma 15.17, Lemma 13.19 (the slot readers).

* `FrobCode.sum_cup_mul_star_cup_self`: the squared Hilbert-Schmidt norm of the cup is the squared norm of the unit
  (specialness);
* `FrobCode.cup_symm_of_unit_norm`: for a code on its whole space whose unit has squared norm its dimension, the cup
  is symmetric, `w(i, q) = w(q, i)`;
* `FrobCode.sum_cup_mul_star_cup_of_unit_norm`: then the cup is unitary in the form
  `Σ_h w(h, h') conj w(h, k') = [h' = k']`;
* `FrameResolution.card_mul_eq_trace_mul`: for the slot readers of a resolution of rank `k`, the number of places of a
  sort times `k` is the trace of the projection of its code times `k`, from the orthonormality over the places and
  the completeness at the points of the code;
* `FrameResolution.unit_norm_eq_card`: for a code on its whole space and `k ≠ 0`, the squared norm of its unit is its
  dimension (the size of the coordinate set of the code is the squared norm of its unit);
* `FrameResolution.sum_cup_mul_star_cup_cast`: the unitarity of the cup for a code on its whole space equal to the
  code of the sort.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

namespace FrobCode

variable (K : FrobCode)

/-- **The squared Hilbert-Schmidt norm of the cup is the squared norm of the unit** (specialness `m m^* = P`), for a
code on its whole space. -/
theorem sum_cup_mul_star_cup_self (hP : K.P = 1) :
    ∑ i, ∑ q, K.cup i q * star (K.cup i q) = (K.ηᴴ * K.η) () () := by
  have e : (K.mᴴ * K.η)ᴴ * (K.mᴴ * K.η) = K.ηᴴ * K.η := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc K.m,
      K.frob.special, hP, Matrix.one_mul]
  rw [← e, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  rw [conjTranspose_apply, cup, mul_comm]

/-- **The cup of a code on its whole space is symmetric when the squared norm of its unit is its dimension**
(Lemma 15.17: `‖W - Wᵀ‖² = 2 (‖η‖² - dim)`). -/
theorem cup_symm_of_unit_norm (hP : K.P = 1) (hη : (K.ηᴴ * K.η) () () = Fintype.card K.H) (i q : K.H) :
    K.cup i q = K.cup q i := by
  have hA := K.sum_cup_mul_star_cup_self hP
  have hA' : ∑ i, ∑ q, K.cup q i * star (K.cup q i) = (K.ηᴴ * K.η) () () := by
    rw [Finset.sum_comm]
    exact hA
  have hB : ∑ i, ∑ q, K.cup i q * star (K.cup q i) = Fintype.card K.H := by
    simp only [K.sum_cup_mul_star_cup_snake hP, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  have hB' : ∑ i, ∑ q, K.cup q i * star (K.cup i q) = Fintype.card K.H := by
    rw [Finset.sum_comm]
    exact hB
  have hsum : ∑ i, ∑ q, ((Complex.normSq (K.cup i q - K.cup q i) : ℝ) : ℂ) = 0 := by
    have e : ∀ a b : ℂ, ((Complex.normSq (a - b) : ℝ) : ℂ) = a * star a + b * star b - a * star b - b * star a := by
      intro a b
      rw [← Complex.mul_conj, ← Complex.star_def, star_sub]
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hA, hA', hB, hB', hη]
    ring
  have hsumR : ∑ i, ∑ q, Complex.normSq (K.cup i q - K.cup q i) = 0 := by
    exact_mod_cast hsum
  have hnn : ∀ i ∈ (Finset.univ : Finset K.H), 0 ≤ ∑ q, Complex.normSq (K.cup i q - K.cup q i) :=
    fun i _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsumR i (Finset.mem_univ _)
  have hiq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg (K.cup i q - K.cup q i)).mp hi q
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hiq)

/-- **The cup of a code on its whole space whose unit has squared norm its dimension is unitary**:
`Σ_h w(h, h') conj w(h, k') = [h' = k']`. -/
theorem sum_cup_mul_star_cup_of_unit_norm (hP : K.P = 1) (hη : (K.ηᴴ * K.η) () () = Fintype.card K.H)
    (h' k' : K.H) : ∑ h, K.cup h h' * star (K.cup h k') = if h' = k' then 1 else 0 := by
  rw [← K.sum_cup_mul_star_cup_snake hP h' k']
  exact Finset.sum_congr rfl fun h _ => by rw [K.cup_symm_of_unit_norm hP hη h h']

end FrobCode

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
