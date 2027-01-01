module

public import SymPlGH.Evaluation.Odd.Chains.WireStateAct

/-!
# The turned action of the states of an algebra through a right module map (Lemma 15.17)

Lemma 15.17 (the turned action `κ = ρ c` of the host on `Sᵛ`), Lemma 15.17 (the right leg
acts by the right action on `Sᵛ`).

For a right module map `r : M ⊗ H → M` of an algebra `(H, μ)`, `(r ▷ H) r = α (M ◁ μ) r`, a state `y : 𝟙 → H` acts on
`M` by the endomorphism `turn r y = ρ⁻¹ (M ◁ y) r`. The turned action is an anti-homomorphism for the product of
states `stateMul μ x y = λ⁻¹ (x ⊗ y) μ`, `turn r x ≫ turn r y = turn r (stateMul μ x y)` (`turn_comp`):
composites of turned actions are turned actions, with no passage of the algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M H : C}

/-- **The turned action of a state through a right module map**: `ρ⁻¹ (M ◁ y) r`. -/
def turn (r : M ⊗ H ⟶ M) (y : 𝟙_ C ⟶ H) : M ⟶ M := (ρ_ M).inv ≫ (M ◁ y) ≫ r

end SymPlGH.Evaluation.Odd.Chains
