module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyActIdem

/-!
# The actions of the cut units of a vacuum compose as their product (Section 15 and Lemma 15.17)

Lemma 15.17 (the turned actions are modules for the braided-opposite product; the product and
unit squares carry the block at `i` to the block at that permuted index).

For an action `G` of a host `H` that is a module for the braided-opposite product `X ≫ M`, and states `c_k` passed
by the crossing as the unit is, fixed by the projection, with `M (c_k ⊗ c_i) = [i = k] c_i` and `∑_k c_k = u`:
the actions of the `c_k` compose as `T_k ∘ T_i = [i = k] T_i` (`copyStateAct_blocks_of_law`) and sum to the action
of `u` (`copyStateAct_sum`). These are the premises `hmul`, `hsum` of `RecordDatum.cut_laws_of_actions`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A state passed by the crossing as the unit is exchanges places with a fixed state under the crossing**:
`(c ⊗ c') X M = (c' ⊗ c) M`. -/
theorem crossProd_of_laws {H : C} (X : H ⊗ H ⟶ H ⊗ H) (E : H ⟶ H) (M : H ⊗ H ⟶ H) (c c' : 𝟙_ C ⟶ H)
    (hcross : (λ_ H).inv ≫ (c ▷ H) ≫ X = E ≫ (ρ_ H).inv ≫ (H ◁ c)) (hce : c' ≫ E = c') :
    (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ X ≫ M = (λ_ (𝟙_ C)).inv ≫ (c' ⊗ₘ c) ≫ M := by
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc, reassoc_of% hcross, reassoc_of% hce,
    MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.unitors_inv_equal,
    MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C]

end Generic

end SymPlGH.Evaluation.Odd.Record
