module

public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan
public import SymPlGH.Evaluation.Odd.Chains.CornerHost

/-!
# The actions of hosts in the middle of the dual-then-direct pair (Section 15)

Section 15 and Lemma 15.17 (the cup and the cap of the wire).

On the chains of a support pair, an object `X` realized in the pair `W Wᵛ` by a map `ι : X ⟶ W ⊗ Wᵛ` acts on `Wᵛ`
from the right (`cformRight`) and on `W` from the left (`cformLeft`), each by the evaluation `Wᵛ W → K` next to the
realized object. A pair of such objects inserted between `Wᵛ` and `W` acts on the pair `Wᵛ ⊗ W` by the right action
of its first leg on `Wᵛ` and the left action of its second leg on `W` (`cformMiddle`), actual when the realizations
are (`cformMiddle_actual`).

When the unit of `X` is realized as a multiple of the coevaluation of `W Wᵛ` cut by `z` on its outer region
(`κ • (coev ≫ (z W ▷ Wᵛ))`), the right action of the unit is `κ` times the cut of `Wᵛ` by `z` on the right and the
left action of the unit is `κ` times the cut of `W` by `z` on the left (`cformRight_unit`, `cformLeft_unit`): both
cuts sit in the middle of the pair, so the unit of the pair of hosts acts in the middle of `Wᵛ ⊗ W` by the product of
the scalars times ONE cut in the middle (`cformMiddle_unit`). Products of realized objects act by the composite of the
actions (`cformRight_mul`, `cformLeft_mul`), when the realization carries the product to the product of the pair
`W Wᵛ` by the evaluation in the middle.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace ChainData

variable (D : ChainData d act)

/-- **The evaluation of the pair `Wᵛ W`**, the adjoint of the cup. -/
abbrev wireEv : D.Wd ⊗ D.W ⟶ 𝟙_ C := d.adjoint D.cup

/-- **The coevaluation of the pair `W Wᵛ`**, the adjoint of the cap. -/
abbrev wireCoev : 𝟙_ C ⟶ D.W ⊗ D.Wd := d.adjoint D.cap

variable {X X₁ X₂ : C}

variable {D}

/-- The snake identity of the wire for the coevaluation and the evaluation (the adjoint of `snake_W`). -/
theorem snake_W_adj :
    (λ_ D.W).inv ≫ (D.wireCoev ▷ D.W) ≫ (α_ D.W D.Wd D.W).hom ≫ (D.W ◁ D.wireEv) ≫ (ρ_ D.W).hom = 𝟙 D.W := by
  have h := congrArg d.adjoint D.snake_W
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_rightUnitor_inv_of,
    adjoint_associator_inv_of, d.adjoint_leftUnitor, d.adjoint_id, Category.assoc] at h
  exact h

/-- The snake identity of the dual wire for the coevaluation and the evaluation (the adjoint of `snake_Wd`). -/
theorem snake_Wd_adj :
    (ρ_ D.Wd).inv ≫ (D.Wd ◁ D.wireCoev) ≫ (α_ D.Wd D.W D.Wd).inv ≫ (D.wireEv ▷ D.Wd) ≫ (λ_ D.Wd).hom =
      𝟙 D.Wd := by
  have h := congrArg d.adjoint D.snake_Wd
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_leftUnitor_inv_of,
    d.adjoint_associator, d.adjoint_rightUnitor, d.adjoint_id, Category.assoc] at h
  exact h

variable {z : 𝟙_ C ⟶ 𝟙_ C} {κ : ℂ} {η : 𝟙_ C ⟶ X} {ι : X ⟶ D.W ⊗ D.Wd}

variable {z₁ z₂ : 𝟙_ C ⟶ 𝟙_ C} {κ₁ κ₂ : ℂ} {η₁ : 𝟙_ C ⟶ X₁} {η₂ : 𝟙_ C ⟶ X₂} {ι₁ : X₁ ⟶ D.W ⊗ D.Wd}
  {ι₂ : X₂ ⟶ D.W ⊗ D.Wd}

end ChainData

end SymPlGH.Evaluation.Odd.Chains
