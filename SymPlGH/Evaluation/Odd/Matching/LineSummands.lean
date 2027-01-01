module

public import SymPlGH.Evaluation.Odd.Matching.GradedPlacements

/-!
# The summands of a matching decomposition

Lemma 15.21 (the partial traces, scalar projections by Lemma 13.1, give `rank Q_a`
and `rank P_a` independent of `a`, and `G / t` is the sum of `P_a ⊗ P_a`).

For `E = Σ_{Q ∈ S} P_Q ⊗ Q` with orthogonal projections on both sides:

* the partial traces are `Tr_Y E = Σ Tr(Q) P_Q` and `Tr_X E = Σ Tr(P_Q) Q` (`ptraceY_form`,
  `ptraceX_form`), and the `X`-coefficients are `A_{yy'} = Σ Q(y, y') P_Q` (`coefficient_form'`);
* a matrix `K` with `(K ⊗ 1) E = E` satisfies `K P_Q = P_Q` for `Q ≠ 0` (`left_summand`), and one with
  `(K ⊗ 1) E = E (K ⊗ 1)` commutes with every `P_Q`, `Q ≠ 0` (`comm_summand`);
* the matching Gram is `Σ Tr(Q) P_Q ⊗ P_Q` (`matchingGram_summands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Matching

open Matrix
open scoped Kronecker ComplexOrder
open SymPlGH.Evaluation.Frames (tensorVec kronecker_mulVec_tensorVec)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The hypotheses on the summands of a matching decomposition. -/
structure Summands (E : Matrix (X × Y) (X × Y) ℂ) (S : Finset (Matrix Y Y ℂ))
    (PQ : Matrix Y Y ℂ → Matrix X X ℂ) : Prop where
  form : E = ∑ Q ∈ S, PQ Q ⊗ₖ Q
  projQ : ∀ Q ∈ S, Q * Q = Q ∧ Qᴴ = Q
  orthQ : ∀ Q ∈ S, ∀ Q' ∈ S, Q ≠ Q' → Q * Q' = 0
  proj_p : ∀ Q ∈ S, PQ Q * PQ Q = PQ Q ∧ (PQ Q)ᴴ = PQ Q
  orthP : ∀ Q ∈ S, ∀ Q' ∈ S, Q ≠ Q' → PQ Q * PQ Q' = 0

variable {E : Matrix (X × Y) (X × Y) ℂ} {S : Finset (Matrix Y Y ℂ)} {PQ : Matrix Y Y ℂ → Matrix X X ℂ}

/-- For a summand decomposition of `E`, its partial trace over `Y` is the sum of the traces of the
    summands `Q` times their `X` parts. -/
theorem ptraceY_form (h : Summands E S PQ) (x x' : X) :
    ∑ y, E (x, y) (x', y) = ∑ Q ∈ S, Q.trace * PQ Q x x' := by
  rw [h.form]
  simp only [Matrix.sum_apply, kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [trace, ← Finset.mul_sum, mul_comm]
  rfl

/-- For a summand decomposition of `E`, its partial trace over `X` is the sum of the traces of the
    `X` parts times the summands `Q`. -/
theorem ptraceX_form (h : Summands E S PQ) (y y' : Y) :
    ∑ x, E (x, y) (x, y') = ∑ Q ∈ S, (PQ Q).trace * Q y y' := by
  rw [h.form]
  simp only [Matrix.sum_apply, kroneckerMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [trace, Finset.sum_mul]
  rfl

/-- Each coefficient of `E` is the corresponding combination of the summand projections. -/
theorem coefficient_form' (h : Summands E S PQ) (y y' : Y) :
    coefficient E y y' = ∑ Q ∈ S, Q y y' • PQ Q := by
  ext x x'
  rw [coefficient, Matrix.of_apply, h.form]
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Multiplying the decomposition by `1 ⊗ Q'` keeps one summand. -/
theorem mul_one_kron (h : Summands E S PQ) {Q' : Matrix Y Y ℂ} (hQ' : Q' ∈ S) :
    E * ((1 : Matrix X X ℂ) ⊗ₖ Q') = PQ Q' ⊗ₖ Q' := by
  rw [h.form, Finset.sum_mul, Finset.sum_eq_single Q']
  · rw [← mul_kronecker_mul, Matrix.mul_one, (h.projQ Q' hQ').1]
  · intro Q hQ hne
    rw [← mul_kronecker_mul, h.orthQ Q hQ Q' hQ' hne, kronecker_zero]
  · intro h'; exact absurd hQ' h'

/-- A nonzero right Kronecker factor may be cancelled. -/
theorem kron_cancel_right {A A' : Matrix X X ℂ} {B : Matrix Y Y ℂ} (hB : B ≠ 0)
    (h : A ⊗ₖ B = A' ⊗ₖ B) : A = A' := by
  obtain ⟨y, y', hy⟩ : ∃ y y', B y y' ≠ 0 := by
    by_contra hall; push Not at hall; exact hB (Matrix.ext hall)
  ext x x'
  have := congrFun (congrFun h (x, y)) (x', y')
  simp only [kroneckerMap_apply] at this
  exact mul_right_cancel₀ hy this

/-- If `K ⊗ 1` fixes `E`, then `K` fixes the `X` part of every nonzero summand. -/
theorem left_summand (h : Summands E S PQ) {K : Matrix X X ℂ} (hK : (K ⊗ₖ (1 : Matrix Y Y ℂ)) * E = E)
    {Q : Matrix Y Y ℂ} (hQ : Q ∈ S) (hQ0 : Q ≠ 0) : K * PQ Q = PQ Q := by
  have e := congrArg (· * ((1 : Matrix X X ℂ) ⊗ₖ Q)) hK
  simp only [Matrix.mul_assoc, mul_one_kron h hQ] at e
  rw [← mul_kronecker_mul, Matrix.one_mul] at e
  exact kron_cancel_right hQ0 e

/-- A matrix commuting with `E` on the first factor commutes with every summand projection. -/
theorem comm_summand (h : Summands E S PQ) {K : Matrix X X ℂ}
    (hK : (K ⊗ₖ (1 : Matrix Y Y ℂ)) * E = E * (K ⊗ₖ (1 : Matrix Y Y ℂ)))
    {Q : Matrix Y Y ℂ} (hQ : Q ∈ S) (hQ0 : Q ≠ 0) : K * PQ Q = PQ Q * K := by
  apply kron_cancel_right hQ0
  calc (K * PQ Q) ⊗ₖ Q = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * (PQ Q ⊗ₖ Q) := by
        rw [← mul_kronecker_mul, Matrix.one_mul]
    _ = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * (E * ((1 : Matrix X X ℂ) ⊗ₖ Q)) := by rw [mul_one_kron h hQ]
    _ = E * (K ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ Q) := by rw [← Matrix.mul_assoc, hK]
    _ = E * (((1 : Matrix X X ℂ) ⊗ₖ Q) * (K ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one]
    _ = (PQ Q ⊗ₖ Q) * (K ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [← Matrix.mul_assoc, mul_one_kron h hQ]
    _ = (PQ Q * K) ⊗ₖ Q := by rw [← mul_kronecker_mul, Matrix.mul_one]

/-! ### The base summand -/

/-- The orthogonal projection onto the line of a vector. -/
def lineProj {Z : Type} [Fintype Z] (v : Z → ℂ) : Matrix Z Z ℂ := (star v ⬝ᵥ v)⁻¹ • vecMulVec v (star v)

/-- A nonzero vector has nonzero squared norm. -/
theorem star_dot_ne_zero {Z : Type} [Fintype Z] {v : Z → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  intro h; exact hv (dotProduct_star_self_eq_zero.1 h)

/-- The line projection onto `v` applied to `u` is the orthogonal projection of `u` onto `v`. -/
theorem lineProj_mulVec {Z : Type} [Fintype Z] (v u : Z → ℂ) :
    lineProj v *ᵥ u = ((star v ⬝ᵥ v)⁻¹ * (star v ⬝ᵥ u)) • v := by
  rw [lineProj, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

/-- The line projection onto `v` fixes `v`. -/
theorem lineProj_mulVec_self {Z : Type} [Fintype Z] {v : Z → ℂ} (hv : v ≠ 0) : lineProj v *ᵥ v = v := by
  rw [lineProj_mulVec, inv_mul_cancel₀ (star_dot_ne_zero hv), one_smul]

/-- The line projection of a vector is self-adjoint. -/
theorem lineProj_herm {Z : Type} [Fintype Z] (v : Z → ℂ) : (lineProj v)ᴴ = lineProj v := by
  rw [lineProj, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀,
    show star (star v ⬝ᵥ v) = star v ⬝ᵥ v by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]]

/-- Matrices agreeing on all vectors are equal. -/
theorem eq_of_mulVec {Z : Type} [Fintype Z] [DecidableEq Z] {A B : Matrix Z Z ℂ}
    (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

/-- If contracting `g` with `y0` gives a multiple of `x0`, then `(1 - P_x0) ⊗ P_y0` kills `g`. -/
theorem kill_of_contract {x0 : X → ℂ} {y0 : Y → ℂ} (hx0 : x0 ≠ 0) {g : X × Y → ℂ}
    (h : ∃ μ : ℂ, ∀ x, ∑ y, star (y0 y) * g (x, y) = μ * x0 x) :
    ((1 - lineProj x0) ⊗ₖ lineProj y0) *ᵥ g = 0 := by
  obtain ⟨μ, hμ⟩ := h
  have hK : (1 - lineProj x0) *ᵥ x0 = 0 := by
    rw [sub_mulVec, one_mulVec, lineProj_mulVec_self hx0, sub_self]
  funext b
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Pi.zero_apply]
  have e : ∀ x', ∑ y', (1 - lineProj x0) b.1 x' * lineProj y0 b.2 y' * g (x', y') =
      (1 - lineProj x0) b.1 x' * ((star y0 ⬝ᵥ y0)⁻¹ * y0 b.2 * (μ * x0 x')) := by
    intro x'
    rw [← hμ x', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [lineProj, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    ring
  simp only [e]
  have := congrFun hK b.1
  simp only [mulVec, dotProduct, Pi.zero_apply] at this
  calc ∑ x', (1 - lineProj x0) b.1 x' * ((star y0 ⬝ᵥ y0)⁻¹ * y0 b.2 * (μ * x0 x'))
      = ((star y0 ⬝ᵥ y0)⁻¹ * y0 b.2 * μ) * ∑ x', (1 - lineProj x0) b.1 x' * x0 x' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ => ?_; ring
    _ = 0 := by rw [this, mul_zero]

/-- **The summand through the product of the units is the line of the unit** (Lemma 15.21). -/
theorem base_line (h : Summands E S PQ) {x0 : X → ℂ} {y0 : Y → ℂ} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (fix : E *ᵥ (fun b => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2)
    (kill : ((1 - lineProj x0) ⊗ₖ lineProj y0) * E = 0) :
    ∃ Q0 ∈ S, Q0 ≠ 0 ∧ Q0 *ᵥ y0 = y0 ∧ PQ Q0 = lineProj x0 := by
  classical
  -- the summands as a family over `S`
  have form : E = ∑ Q : S, PQ Q ⊗ₖ (Q : Matrix Y Y ℂ) := by rw [h.form, ← Finset.sum_coe_sort]
  have idem : ∀ Q : S, PQ Q * PQ Q = PQ Q := fun Q => (h.proj_p Q Q.2).1
  have orth : ∀ Q Q' : S, Q ≠ Q' → PQ Q * PQ Q' = 0 :=
    fun Q Q' hne => h.orthP Q Q.2 Q' Q'.2 (fun e => hne (Subtype.ext e))
  have fix' : (∑ Q : S, PQ Q ⊗ₖ (Q : Matrix Y Y ℂ)) *ᵥ tensorVec x0 y0 = tensorVec x0 y0 := by
    rw [← form]; exact fix
  -- a summand not killing `x₀`
  obtain ⟨Q0, hQ0⟩ : ∃ Q0 : S, PQ Q0 *ᵥ x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have : E *ᵥ (fun b => x0 b.1 * y0 b.2) = 0 := by
      rw [form]
      funext b
      simp only [sum_mulVec, Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun Q _ => ?_
      have := congrArg (fun v => ((v b.1) * ((Q : Matrix Y Y ℂ) *ᵥ y0) b.2)) (hall Q)
      simp only [Pi.zero_apply, zero_mul] at this
      rw [← this]
      simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [fix] at this
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hx0
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hy0
    have := congrFun this (x, y)
    exact mul_ne_zero hx hy this
  have hQy : (Q0 : Matrix Y Y ℂ) *ᵥ y0 = y0 :=
    fixed_of_support (Q := fun Q : S => (Q : Matrix Y Y ℂ)) idem orth fix' Q0 hQ0
  have hQne : (Q0 : Matrix Y Y ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mulVec] at hQy; exact hy0 hQy.symm
  have hL : lineProj y0 *ᵥ y0 = y0 := lineProj_mulVec_self hy0
  have hKP : (1 - lineProj x0) * PQ Q0 = 0 :=
    base_summand_line (P := fun Q : S => PQ Q) (Q := fun Q : S => (Q : Matrix Y Y ℂ)) idem orth hy0 hL
      (by rw [← form]; exact kill) hQy
  refine ⟨Q0, Q0.2, hQne, hQy, ?_⟩
  set P := PQ Q0
  have hPP := idem Q0
  have hPh : Pᴴ = P := (h.proj_p Q0 Q0.2).2
  have hPx : lineProj x0 * P = P := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hKP; exact hKP.symm
  have hPPx : P * lineProj x0 = P := by
    have := congrArg conjTranspose hPx
    rwa [conjTranspose_mul, hPh, lineProj_herm] at this
  set α := (star x0 ⬝ᵥ x0)⁻¹ * (star x0 ⬝ᵥ (P *ᵥ x0))
  have hPx0 : P *ᵥ x0 = α • x0 := by
    rw [← hPx, ← mulVec_mulVec, lineProj_mulVec]
  have hα : α = 1 := by
    have h2 : P *ᵥ (P *ᵥ x0) = P *ᵥ x0 := by rw [mulVec_mulVec, hPP]
    rw [hPx0, mulVec_smul, hPx0, smul_smul] at h2
    have hαne : α ≠ 0 := by
      intro h0; apply hQ0; rw [hPx0, h0, zero_smul]
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hx0
    have := congrFun h2 x
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have : α * α = α * 1 := by
      have := mul_right_cancel₀ hx this; rw [this, mul_one]
    exact mul_left_cancel₀ hαne this
  apply eq_of_mulVec
  intro u
  rw [← hPPx, ← mulVec_mulVec, lineProj_mulVec, mulVec_smul, hPx0, hα, one_smul]

/-! ### Weights and the support of the partial trace -/

/-- A nonzero orthogonal projection has nonzero trace. -/
theorem trace_ne_zero_of_proj {Z : Type} [Fintype Z] [DecidableEq Z] {P : Matrix Z Z ℂ}
    (idem : P * P = P) (herm : Pᴴ = P) (h : P ≠ 0) : P.trace ≠ 0 :=
  fun t => h (eq_zero_of_trace_eq_zero idem herm t)

/-- If the partial trace over `Y` is `c1` times a projection, every good summand has trace `c1`. -/
theorem trY_weights (h : Summands E S PQ) {c1 : ℂ} {R : Matrix X X ℂ} (hR : R * R = R)
    (hTr : (Matrix.of fun x x' => ∑ y, E (x, y) (x', y)) = c1 • R) :
    ∀ Q ∈ S, Q ≠ 0 → PQ Q ≠ 0 → Q.trace = c1 := by
  classical
  intro Q hQ hQ0 hP
  have eq : ∑ a : S, (a : Matrix Y Y ℂ).trace • PQ a = c1 • R := by
    rw [← hTr]
    ext x x'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ptraceY_form h]
    exact (Finset.sum_coe_sort S (fun Q => Q.trace * PQ Q x x'))
  rcases weight_eq_zero_or (P := fun a : S => PQ a) (fun a => (h.proj_p a a.2).1)
    (fun a b hab => h.orthP a a.2 b b.2 (fun e => hab (Subtype.ext e))) _ hR eq ⟨Q, hQ⟩ hP with z | z
  · exact absurd z (trace_ne_zero_of_proj (h.projQ Q hQ).1 (h.projQ Q hQ).2 hQ0)
  · exact z

/-- If the partial trace over `X` is `c2` times a projection, every good summand projection has
    trace `c2`. -/
theorem trX_weights (h : Summands E S PQ) {c2 : ℂ} {R : Matrix Y Y ℂ} (hR : R * R = R)
    (hTr : (Matrix.of fun y y' => ∑ x, E (x, y) (x, y')) = c2 • R) :
    ∀ Q ∈ S, Q ≠ 0 → PQ Q ≠ 0 → (PQ Q).trace = c2 := by
  classical
  intro Q hQ hQ0 hP
  have eq : ∑ a : S, (PQ a).trace • (a : Matrix Y Y ℂ) = c2 • R := by
    rw [← hTr]
    ext y y'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ptraceX_form h]
    exact (Finset.sum_coe_sort S (fun Q => (PQ Q).trace * Q y y'))
  rcases weight_eq_zero_or (P := fun a : S => (a : Matrix Y Y ℂ)) (fun a => (h.projQ a a.2).1)
    (fun a b hab => h.orthQ a a.2 b b.2 (fun e => hab (Subtype.ext e))) _ hR eq ⟨Q, hQ⟩ hQ0 with z | z
  · exact absurd z (trace_ne_zero_of_proj (h.proj_p Q hQ).1 (h.proj_p Q hQ).2 hP)
  · exact z

/-- The sum of the summands over the nonzero `Q`. -/
def psum (S : Finset (Matrix Y Y ℂ)) (PQ : Matrix Y Y ℂ → Matrix X X ℂ) : Matrix X X ℂ :=
  ∑ Q ∈ S.filter (· ≠ 0), PQ Q

/-- The partial trace over `Y` is `c1` times the sum of the summand projections. -/
theorem trY_eq_psum (h : Summands E S PQ) {c1 : ℂ}
    (hw : ∀ Q ∈ S, Q ≠ 0 → PQ Q ≠ 0 → Q.trace = c1) :
    (Matrix.of fun x x' => ∑ y, E (x, y) (x', y)) = c1 • psum S PQ := by
  classical
  ext x x'
  simp only [Matrix.of_apply, ptraceY_form h, psum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · by_cases hP : PQ Q = 0
    · simp [hP, hQ0]
    · rw [hw Q hQ hQ0 hP]; simp [hQ0]

/-- The sum of the summand projections fixes each summand projection. -/
theorem psum_mul_summand (h : Summands E S PQ) {Q : Matrix Y Y ℂ} (hQ : Q ∈ S) (hQ0 : Q ≠ 0) :
    psum S PQ * PQ Q = PQ Q := by
  classical
  rw [psum, Finset.sum_mul, Finset.sum_eq_single Q]
  · exact (h.proj_p Q hQ).1
  · intro Q' hQ' hne
    exact h.orthP Q' (Finset.mem_filter.1 hQ').1 Q hQ hne
  · intro hn; exact absurd (Finset.mem_filter.2 ⟨hQ, hQ0⟩) hn

/-- The sum of the summand projections is self-adjoint. -/
theorem psum_herm (h : Summands E S PQ) : (psum S PQ)ᴴ = psum S PQ := by
  rw [psum, conjTranspose_sum]
  exact Finset.sum_congr rfl fun Q hQ => (h.proj_p Q (Finset.mem_filter.1 hQ).1).2

/-- The sum of the summand projections is idempotent. -/
theorem psum_idem (h : Summands E S PQ) : psum S PQ * psum S PQ = psum S PQ := by
  conv_lhs => rw [psum, Matrix.mul_sum]
  rw [psum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  exact psum_mul_summand h (Finset.mem_filter.1 hQ).1 (Finset.mem_filter.1 hQ).2

/-- A matrix acting trivially on `E` from the left fixes the sum of the summand projections. -/
theorem psum_left (h : Summands E S PQ) {K : Matrix X X ℂ} (hK : (K ⊗ₖ (1 : Matrix Y Y ℂ)) * E = E) :
    K * psum S PQ = psum S PQ := by
  rw [psum, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun Q hQ =>
    left_summand h hK (Finset.mem_filter.1 hQ).1 (Finset.mem_filter.1 hQ).2

/-- The sum of the summand projections fixes `x0`. -/
theorem psum_fix (h : Summands E S PQ) {x0 : X → ℂ} (hx0 : x0 ≠ 0) {Q0 : Matrix Y Y ℂ} (hQ0 : Q0 ∈ S)
    (hQ00 : Q0 ≠ 0) (hP0 : PQ Q0 = lineProj x0) : psum S PQ *ᵥ x0 = x0 := by
  have e : x0 = PQ Q0 *ᵥ x0 := by rw [hP0, lineProj_mulVec_self hx0]
  conv_lhs => rw [e]
  rw [mulVec_mulVec, psum_mul_summand h hQ0 hQ00, ← e]

/-- **A projection of trace one is the line of any nonzero column.** -/
theorem eq_lineProj_of_trace_one {Z : Type} [Fintype Z] [DecidableEq Z] {P : Matrix Z Z ℂ}
    (idem : P * P = P) (herm : Pᴴ = P) (tr : P.trace = 1) {v : Z → ℂ} (hv : v ≠ 0)
    (hPv : P *ᵥ v = v) : P = lineProj v := by
  set Lv := lineProj v
  have hLL : Lv * Lv = Lv := by
    apply eq_of_mulVec; intro u
    rw [← mulVec_mulVec, lineProj_mulVec v u, mulVec_smul, lineProj_mulVec_self hv]
  have hPL : P * Lv = Lv := by
    apply eq_of_mulVec; intro u
    rw [← mulVec_mulVec, lineProj_mulVec, mulVec_smul, hPv]
  have hLP : Lv * P = Lv := by
    have := congrArg conjTranspose hPL
    rwa [conjTranspose_mul, herm, lineProj_herm] at this
  have hD : (P - Lv) * (P - Lv) = P - Lv := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, idem, hPL, hLP, hLL]; abel
  have hDh : (P - Lv)ᴴ = P - Lv := by rw [conjTranspose_sub, herm, lineProj_herm]
  have hLtr : Lv.trace = 1 := by
    rw [show Lv = lineProj v from rfl, lineProj, trace_smul, trace_vecMulVec, smul_eq_mul,
      dotProduct_comm v, inv_mul_cancel₀ (star_dot_ne_zero hv)]
  have hDtr : (P - Lv).trace = 0 := by rw [trace_sub, tr, hLtr, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_trace_eq_zero hD hDh hDtr)

end SymPlGH.Evaluation.Odd.Matching
