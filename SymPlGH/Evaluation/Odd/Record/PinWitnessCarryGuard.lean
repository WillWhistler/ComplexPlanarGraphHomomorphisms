module

public import SymPlGH.Evaluation.Odd.Record.PinWitnessCarry

/-!
# The pinwise law beside the factors carrying the exterior pin, at the factors that do not vanish
(Lemmas 13.19 and 15.17)

Lemmas 13.19 and 15.17.

The pinned data of a reader law ask for the pinwise law only beside the refined factors `A_x ρ_r ρ_(s')`. So the law
at the same pin is needed only beside `A_x ρ_r`: `A_x ρ_r ⊗ Σ_(s, z) d_(s z x r) P_s τ_(r z) = A_x ρ_r ⊗ σ_(r x) P_r`,
which says nothing at a vanishing factor (`weighted_law_carry_guard`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {Rg Λ T : Type} [Fintype Rg] [DecidableEq Rg] [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

/-- **The pinwise law beside the factors carrying the exterior pin, from the law beside the factors**: if at every
pin `r`, `A_x ρ_r ⊗ Σ_(s, z) d_(s z x r) P_s τ_(r z) = A_x ρ_r ⊗ σ_(r x) P_r`, then the weighted law holds with the
coefficients `c'`. -/
theorem weighted_law_carry_guard {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : Λ → Matrix Rg Rg ℂ) (ρ : T → Matrix Rg Rg ℂ)
    (d : T → Λ → Λ → T → ℂ) (horth : ∀ s r, ρ s * ρ r = if s = r then ρ r else 0)
    (P : T → Matrix V W ℂ) (τ : T × Λ → Matrix W W ℂ) (σ : T × Λ → Matrix V V ℂ)
    (h : ∀ x r, (A x * ρ r) ⊗ₖ (∑ s, ∑ z, d s z x r • (P s * τ (r, z))) = (A x * ρ r) ⊗ₖ (σ (r, x) * P r))
    (rx : T × Λ) (s' : T) :
    (A rx.2 * ρ rx.1 * ρ s') ⊗ₖ (∑ s, ∑ rz : T × Λ, carryCoeff d s rz rx s' • (P s * τ rz)) =
      (A rx.2 * ρ rx.1 * ρ s') ⊗ₖ (σ rx * P s') := by
  obtain ⟨r, x⟩ := rx
  by_cases hr : r = s'
  · subst hr
    have e : ∑ s, ∑ rz : T × Λ, carryCoeff d s rz (r, x) r • (P s * τ rz) =
        ∑ s, ∑ z, d s z x r • (P s * τ (r, z)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun r' _ h' => Finset.sum_eq_zero fun z _ => by
        simp [carryCoeff, Ne.symm h']) (fun h' => absurd (Finset.mem_univ _) h')]
      simp [carryCoeff]
    have e2 : A x * ρ r * ρ r = A x * ρ r := by
      rw [Matrix.mul_assoc, horth]
      simp
    rw [e, e2]
    exact h x r
  · simp only [Matrix.mul_assoc, horth, hr, ite_false, Matrix.mul_zero, Matrix.zero_kronecker]

end SymPlGH.Evaluation.Odd.Record
