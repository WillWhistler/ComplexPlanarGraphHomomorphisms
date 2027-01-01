module

public import SymPlGH.Paper.Section36Residual

@[expose] public section

attribute [local simp] Function.swap

/-!
# No residual pump: every real nonnegative positive semidefinite member is a multiple of a
projection (Lemma 36.4)

Lemma 36.4 as printed. At a host whose problem is not `#P`-hard, for an extremal pump with a
separated chart and the standing unit diagonal of the core, every member of `Σ(2)` that is a real
matrix with nonnegative entries and is positive semidefinite is a multiple of a projection (a
symmetric idempotent); in particular no such member has two distinct positive eigenvalues.

* `eq_smul_projection_of_not_isPump`: a real nonnegative positive semidefinite matrix that is no
  pump is a multiple of a symmetric idempotent.
* `lemma_36_4`: the lemma.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Residual

open SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.FiniteType
open scoped Matrix

/-- **A real nonnegative positive semidefinite matrix without two distinct positive eigenvalues
is a multiple of a projection**: `Q = c E` with `E² = E` and `Eᵀ = E`. -/
theorem eq_smul_projection_of_not_isPump {C : Type} [Fintype C] [DecidableEq C]
    (Q : Matrix C C ℝ) (nn : ∀ i j, 0 ≤ Q i j) (psd : Q.PosSemidef) (h : ¬ IsPump Q) :
    ∃ (c : ℝ) (E : Matrix C C ℝ), E * E = E ∧ Eᵀ = E ∧ Q = c • E := by
  obtain ⟨s, hs⟩ := SymPlGH.FiniteType.exists_sq_eq_smul_of_not_isPump Q nn psd h
  have hT : Qᵀ = Q := by
    have := psd.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  by_cases s0 : s = 0
  · refine ⟨0, 0, by simp, by simp, ?_⟩
    rw [s0, zero_smul] at hs
    rw [zero_smul]
    ext i j
    have hii : ∑ k, Q i k * Q i k = 0 := by
      have := congrFun (congrFun hs i) i
      simp only [Matrix.mul_apply, Matrix.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← congrFun (congrFun hT k) i, Matrix.transpose_apply]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (Q i k))).mp hii j
      (Finset.mem_univ _)
    simpa using mul_self_eq_zero.mp this
  · refine ⟨s, s⁻¹ • Q, ?_, ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul, smul_smul]
      congr 1
      field_simp
    · rw [Matrix.transpose_smul, hT]
    · rw [smul_smul, mul_inv_cancel₀ s0, one_smul]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Lemma 36.4** (no residual pump). Suppose that the problem is not `#P`-hard, let `X` be an
extremal pump with a separated chart, and let the core have unit diagonal. Then every member of
`Σ(2)` that is a real matrix `Q` with nonnegative entries and is positive semidefinite is a
multiple of a projection: `Q = c E` with `E² = E` and `Eᵀ = E`. In particular no such member has
two distinct positive eigenvalues. -/
theorem lemma_36_4 (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) :
    (∀ f ∈ (residualCalculus C ι).mem 2, ∀ Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ,
      (∀ x y, f [x, y] = (Q x y : ℂ)) → (∀ a b, 0 ≤ Q a b) → Q.PosSemidef →
        ∃ (c : ℝ) (E : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ),
          E * E = E ∧ Eᵀ = E ∧ Q = c • E) ∧
      ResidualNoPump C ι := by
  have np := noResidualPump hdiag nh hX C ι
  exact ⟨fun f hf Q hQ nn psd => eq_smul_projection_of_not_isPump Q nn psd (np f hf Q hQ), np⟩

end SymPlGH.Paper.Residual
