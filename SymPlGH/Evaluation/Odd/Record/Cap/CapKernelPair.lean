module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootNorms

/-!
# The kernel of two reduced operators as a sum of squared pairings

Lemma 15.23 (the kernel `Tr(M_z M_w)` of two states). For states `t, t'` on `A × B × C`,
`Tr(ρ(t) ρ(t')) = Σ_{(a,c),(a',c')} |⟨t'(a',·,c'), t(a,·,c)⟩|²` (`trace_reducedOperator_mul`): the pairing on the
middle factor of one state with the conjugate of the other, squared and summed over the outer factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap

section Pairing

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The pairing of two states on the middle factor. -/
def statePairing (t t' : A × B × C → ℂ) (p p' : A × C) : ℂ :=
  ∑ b, t (p.1, b, p.2) * star (t' (p'.1, b, p'.2))

/-- **The kernel of two reduced operators is the sum of the squared pairings.** -/
theorem trace_reducedOperator_mul (t t' : A × B × C → ℂ) :
    (reducedOperator t * reducedOperator t').trace =
      ∑ p : A × C, ∑ p' : A × C, statePairing t t' p p' * star (statePairing t t' p p') := by
  classical
  let T : Matrix B (A × C) ℂ := Matrix.of fun b p => t (p.1, b, p.2)
  let T' : Matrix B (A × C) ℂ := Matrix.of fun b p => t' (p.1, b, p.2)
  have hρ : ∀ (s : A × B × C → ℂ), reducedOperator s =
      (Matrix.of fun b (p : A × C) => s (p.1, b, p.2)) * (Matrix.of fun b (p : A × C) => s (p.1, b, p.2))ᴴ := by
    intro s
    ext b b'
    simp only [reducedOperator, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  rw [hρ t, hρ t']
  change (T * Tᴴ * (T' * T'ᴴ)).trace = _
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc T', ← Matrix.mul_assoc Tᴴ]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  have h1 : (Tᴴ * T') p p' = star (statePairing t t' p p') := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, statePairing, star_sum, star_mul', star_star, T, T',
      Matrix.of_apply]
  have h2 : (T'ᴴ * T) p' p = statePairing t t' p p' := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, statePairing, T, T', Matrix.of_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [h1, h2, mul_comm]

end Pairing

end SymPlGH.Evaluation.Odd.Record
