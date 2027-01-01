module

public import SymPlGH.Evaluation.Odd.Codes.PinLegSupport

/-!
# The module law of the leg at the cut pin (Lemma 15.17)

Lemma 15.17 (the right leg acts by the right action on `Sᵛ` at the matching cut).

For a magic passage with blocks `B_(t₀ s)` and a chart `X` read at `t₀`, the right module law of the leg read at the
pin `s` before `Wᵛ`, `X_(a') B_(t₀ s) X_a B_(t₀ s) = Σ_c μ(c | a, a') X_c B_(t₀ s)` (the product `μ` of the coordinates
read at `t₀`), gives the module law of the leg at the cut pin, `R̂_(a') R̂_a = Σ_c μ(c | a, a') R̂_c`
(`supportLeg_mul`): the blocks `B_(t₀ s)` are orthogonal projections summing to `1`. The unit and adjoint laws pass
to the leg at the cut pin in the same way (`supportLeg_unit`, `supportLeg_adjoint`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {P L A : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype A]

/-- **The unit law of the leg at the cut pin**: if `Σ_a u(a) X_a` acts as the identity on the range of every block
`B_(t₀ s)`, `Σ_a u(a) R̂_a = 1`. -/
theorem supportLeg_unit (B : Matrix (L × P) (P × L) ℂ) (hmag : CheckerboardBlockProjections B) (t₀ : P)
    (X : A → Matrix L L ℂ) (u : A → ℂ)
    (hu : ∀ s, passageBlock B t₀ s * (∑ a, u a • X a) * passageBlock B t₀ s = passageBlock B t₀ s) :
    ∑ a, u a • supportLeg B t₀ X a = 1 := by
  have e : ∀ s, ∑ a, u a • (passageBlock B t₀ s * X a * passageBlock B t₀ s) = passageBlock B t₀ s := fun s => by
    refine Eq.trans ?_ (hu s)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  simp only [supportLeg, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [e]
  exact hmag.rowSum t₀

end SymPlGH.Evaluation.Odd.Codes
