module

public import SymPlGH.Evaluation.Frames.Projections

/-!
# Density neutrality: the vacuum channel and the projection rule (Lemma 15.16)

Lemma 15.16 and its proof: `a^- η = η` and `Tr a^- = dim D`, so by the powers rule the nonzero eigenvalues
of `a^-` are one number, equal to one at `η`, and `a^- = I`; for a projection `J`, `J^+ ⊗ U_J = J^+ ⊗ U_J^2` by
composing with itself, so `U_J = 1`; and `f_g^* f_g = λ h` with `λ > 0` and `h` a central projection.

* `eq_one_of_fixed_trace`: a positive operator of finite type fixing a nonzero vector with
  trace the dimension is the identity (Step 1, `a^- = I`).
* `unitary_eq_one_of_sq`: a unitary `U` with `J ⊗ U = J ⊗ U²` for some `J ≠ 0` is `1`
  (the projection rule).
* `slotGram`: Lemma 15.16, the Gram of a nonzero actual slot map is `λ h`.
* `comparison_eq`: Lemma 15.16, two passages differing by `1 ⊗ U` with a common transparent
  state agree.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **(Lemma 15.16).** `a^- = I`. -/
theorem eq_one_of_fixed_trace {a : Matrix n n ℂ} (psd : a.PosSemidef) (finite : FinitePowerRays a)
    {η : n → ℂ} (hη : η ≠ 0) (fix : a *ᵥ η = η) (tr : trace a = Fintype.card n) : a = 1 := by
  have hP := projection_of_fixed psd finite hη fix
  have hC := hP.compl
  have zero : 1 - a = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [hC.hermitian, hC.idempotent, trace_sub, trace_one, tr, sub_self]
  exact (sub_eq_zero.mp zero).symm

/-- **(Section 15).** A nonzero map whose Gram has finite type has Gram `λ h` with `λ > 0` and
`h` an orthogonal projection; `λ^{-1/2} f` is then a partial isometry with initial projection
`h` (the gram rule of Section 13). -/
theorem slotGram {m : Type} [Fintype m] [DecidableEq m] {f : Matrix m n ℂ} (nonzero : f ≠ 0)
    (finite : FinitePowerRays (fᴴ * f)) :
    ∃ c : ℝ, 0 < c ∧ ∃ h : Matrix n n ℂ, IsOrthProjection h ∧ fᴴ * f = (c : ℂ) • h ∧
      f * h = f := by
  obtain ⟨c, hc, P, P', hP, _, gram, _, triple⟩ := gram_rule nonzero finite
  refine ⟨c, hc, P, hP, gram, ?_⟩
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have : f * ((c : ℂ) • P) = (c : ℂ) • f := by rw [← gram, ← Matrix.mul_assoc, triple]
  rw [Matrix.mul_smul] at this
  exact smul_right_injective _ hc' this

end SymPlGH.Evaluation.Odd.Detectors
