module

public import SymPlGH.Evaluation.Odd.Codes.PinLegSupport

/-!
# The module law of the leg at the cut pin from the module law at every pin (Lemma 15.17)

See Lemma 15.17.

When the leg read at the pin `s` before `Wᵛ` is `ρ_s(a) = B_(t₀ s) X_a B_(t₀ s)` and satisfies the right module law
`ρ_s(a') ρ_s(a) = Σ_c μ(c | a, a') ρ_s(c)` at every pin, the leg at the cut pin `R̂_a = Σ_s ρ_s(a)` satisfies it
(`supportLeg_mul_of_pins`): the products of the legs at different pins vanish, the blocks `B_(t₀ s)` being orthogonal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {P L A : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype A]

/-- **The module law of the leg at the cut pin from the module law at every pin** (Lemma 15.17). -/
theorem supportLeg_mul_of_pins (B : Matrix (L × P) (P × L) ℂ) (hmag : CheckerboardBlockProjections B) (t₀ : P)
    (X : A → Matrix L L ℂ) (μ : Matrix A (A × A) ℂ)
    (hmod : ∀ s a a', passageBlock B t₀ s * X a' * passageBlock B t₀ s * (passageBlock B t₀ s * X a *
      passageBlock B t₀ s) = ∑ c, μ c (a, a') • (passageBlock B t₀ s * X c * passageBlock B t₀ s)) (a a' : A) :
    supportLeg B t₀ X a' * supportLeg B t₀ X a = ∑ c, μ c (a, a') • supportLeg B t₀ X c := by
  have hrow : ∀ s s', passageBlock B t₀ s * passageBlock B t₀ s' =
      if s = s' then passageBlock B t₀ s else 0 := fun s s' => hmag.rowProduct t₀ s s'
  have hcross : ∀ s s', s ≠ s' → passageBlock B t₀ s * X a' * passageBlock B t₀ s *
      (passageBlock B t₀ s' * X a * passageBlock B t₀ s') = 0 := fun s s' h => by
    have h0 : passageBlock B t₀ s * passageBlock B t₀ s' = 0 := by simp [hrow, h]
    calc passageBlock B t₀ s * X a' * passageBlock B t₀ s * (passageBlock B t₀ s' * X a * passageBlock B t₀ s')
        = passageBlock B t₀ s * X a' * (passageBlock B t₀ s * passageBlock B t₀ s') * (X a * passageBlock B t₀ s') := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0]; simp
  calc supportLeg B t₀ X a' * supportLeg B t₀ X a
      = ∑ s, passageBlock B t₀ s * X a' * passageBlock B t₀ s * (passageBlock B t₀ s * X a *
          passageBlock B t₀ s) := by
        simp only [supportLeg, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single s (fun s' _ h => hcross s s' (Ne.symm h)) (by simp)]
    _ = ∑ c, μ c (a, a') • supportLeg B t₀ X c := by
        simp only [hmod, supportLeg, Finset.smul_sum]
        exact Finset.sum_comm

end SymPlGH.Evaluation.Odd.Codes
