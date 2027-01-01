module

public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan

/-!
# The action of a pair of hosts from the exterior of the dual-then-direct pair (Section 10)

See Section 10.

On the chains of a support pair, a pair of objects `X₁ ⊗ X₂` acting on the dual wire from the left (`hL`) and on the
wire from the right (`hR`) acts on the pair `Wᵛ ⊗ W` from its exterior (`pairOuter`): the second leg passes the pair
by a passage `π`, then the first leg acts on `Wᵛ` from the left and the second on `W` from the right. It is actual
when the actions and the passage are (`pairOuter_actual`).

For two states `η₁`, `η₂` of the legs, with the second passed literally by `π`, the action splits into the action of
the first state on `Wᵛ` and of the second on `W` (`pairOuter_states`). When the two actions of the states are scalar
multiples of the cut of `Wᵛ` on the right and of `W` on the left, the states act by the product of the scalars times
the cut of the middle region of `Wᵛ ⊗ W` (`pairOuter_unit`).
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

variable (D : ChainData d act) {X₁ X₂ : C}

/-- The left action of the first leg on the pair `Wᵛ ⊗ W`, through its left action on `Wᵛ`. -/
def outerLeft (hL : X₁ ⊗ D.Wd ⟶ D.Wd) : X₁ ⊗ (D.Wd ⊗ D.W) ⟶ D.Wd ⊗ D.W :=
  (α_ X₁ D.Wd D.W).inv ≫ (hL ▷ D.W)

/-- The right action of the second leg on the pair `Wᵛ ⊗ W`, through its right action on `W`. -/
def outerRight (hR : D.W ⊗ X₂ ⟶ D.W) : (D.Wd ⊗ D.W) ⊗ X₂ ⟶ D.Wd ⊗ D.W :=
  (α_ D.Wd D.W X₂).hom ≫ (D.Wd ◁ hR)

/-- **The action of a pair of legs from the exterior of the pair `Wᵛ ⊗ W`** (for Lemma 10.4): the second leg passes the
pair by `π`, the first acts on `Wᵛ` from the left and the second on `W` from the right. -/
def pairOuter (hL : X₁ ⊗ D.Wd ⟶ D.Wd) (hR : D.W ⊗ X₂ ⟶ D.W) (π : X₂ ⊗ (D.Wd ⊗ D.W) ⟶ (D.Wd ⊗ D.W) ⊗ X₂) :
    (X₁ ⊗ X₂) ⊗ (D.Wd ⊗ D.W) ⟶ D.Wd ⊗ D.W :=
  (α_ X₁ X₂ (D.Wd ⊗ D.W)).hom ≫ (X₁ ◁ π) ≫ (α_ X₁ (D.Wd ⊗ D.W) X₂).inv ≫ (D.outerLeft hL ▷ X₂) ≫
    D.outerRight hR

variable {D}

end ChainData

end SymPlGH.Evaluation.Odd.Chains
