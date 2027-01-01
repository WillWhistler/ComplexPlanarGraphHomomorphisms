module

public import SymPlGH.Paper.ShiftRuleOnce

/-!
# The opposite rule (Lemma 28.10)

Under the hypothesis on the quotients for `I_p ⊗ W_κ ⊗ 1_t̄`, for every bit vector `δ` such that
`κ^δ` is taken once, and every class `γ` of columns, there are a unimodular `ε_{γ,δ}` on the rows
and a sign `σ_{γ,δ}` on `γ` with `V_γ((j, s + δ), c) = ε_{γ,δ}(j, s) σ_{γ,δ}(c) V_γ((j, s), c)`;
in particular, at `δ = 1`, `V_γ(i*, c) = ε_γ(i) σ_γ(c) V_γ(i, c)`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.ShiftRule

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel
open scoped ComplexConjugate

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ}

/-- **Lemma 28.10 (the opposite rule).** Under the hypothesis on the quotients, for every bit
vector `δ` such that `κ^δ` is taken once and every class `γ` of columns, there are a function
`ε_{γ,δ}` on the rows with values of absolute value one and a sign `σ_{γ,δ}` on `γ` such that
`V_γ((j, s + δ), c) = ε_{γ,δ}(j, s) σ_{γ,δ}(c) V_γ((j, s), c)` for all rows and all `c ∈ γ`; in
particular, with `ε_γ = ε_{γ,1}` and `σ_γ = σ_{γ,1}`, `V_γ(i*, c) = ε_γ(i) σ_γ(c) V_γ(i, c)`. -/
theorem lemma_28_10_core (R : RatioCube lab ρ K) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) :
    (∀ δ : Fin e → Bool, TakenOnce ρ δ → ∀ γ : R.J,
      ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ σ : ι → ℂ,
        (∀ c, R.cls c = γ → σ c = 1 ∨ σ c = -1) ∧
        ∀ i c, R.cls c = γ → R.V γ (shift δ i) c = ε i * σ c * R.V γ i c) ∧
    (∀ γ : R.J,
      ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ σ : ι → ℂ,
        (∀ c, R.cls c = γ → σ c = 1 ∨ σ c = -1) ∧
        ∀ i c, R.cls c = γ → R.V γ (anti i) c = ε i * σ c * R.V γ i c) := by
  refine ⟨fun δ hδ γ => RatioCube.shiftRule R hρ hδ γ, fun γ => ?_⟩
  obtain ⟨ε, hε, σ, hσ, hV⟩ := RatioCube.shiftRule R hρ (takenOnce_ones hρ) γ
  exact ⟨ε, hε, σ, hσ, fun i c hc => by rw [← shift_ones]; exact hV i c hc⟩

end SymPlGH.Paper.ShiftRule
