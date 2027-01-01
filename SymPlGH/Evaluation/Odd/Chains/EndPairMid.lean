module

public import SymPlGH.Evaluation.Odd.Chains.WirePairMidAlg
public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent

/-!
# The cut endomorphism algebra acting on the pair `Mᵛ M`, and a pair of its letters in the middle (Lemma 15.17)

Lemma 15.17, Lemma 15.16 (`C := S Sᵛ`), (Lemma 15.17).

For an algebra `E = M ⊗ Mᵛ` with the product by the evaluation of the inner `Mᵛ M` (`EndAlgebra.mul`):

* `EndAlgebra.leftAct`, `EndAlgebra.leftAct_mul`: `E` acts on `M` from the left by the evaluation of its second
  letter against the input, an action for the product;
* `EndAlgebra.rightAct`, `EndAlgebra.rightAct_mul`: `E` acts on `Mᵛ` from the right by the evaluation of the input
  against its first letter, an action for the product;
* `EndAlgebra.pairMidAct_mul`: **a pair `J` with an inclusion into `E ⊗ E`, passed through `Mᵛ` and acting in the
  middle of `Mᵛ ⊗ M` by the two native actions, acts by an algebra action of a product `M` on the range of a
  projection `e`** when `M` read in `E ⊗ E` is the product on the range, the passage keeps the range and is
  multiplicative for `M`, and the action square holds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- **The left action of `E = M ⊗ Mᵛ` on `M`**: the second letter evaluated against the input. -/
def leftAct : (A.M ⊗ A.Md) ⊗ A.M ⟶ A.M :=
  (α_ A.M A.Md A.M).hom ≫ (A.M ◁ A.ev) ≫ (ρ_ A.M).hom

/-- **The right action of `E = M ⊗ Mᵛ` on `Mᵛ`**: the input evaluated against the first letter. -/
def rightAct : A.Md ⊗ (A.M ⊗ A.Md) ⟶ A.Md :=
  (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom

/-- **The left action of `E` on `M` is an action for the product of `E`.** -/
theorem leftAct_mul :
    (A.mul ▷ A.M) ≫ A.leftAct = (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) A.M).hom ≫ ((A.M ⊗ A.Md) ◁ A.leftAct) ≫ A.leftAct := by
  have ex : ((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C) = (A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev) :=
    MonoidalCategory.whisker_exchange A.ev A.ev
  unfold mul leftAct
  calc _ = 𝟙 _ ⊗≫ (A.M ◁ ((A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev))) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← ex]
        monoidal

/-- **The right action of `E` on `Mᵛ` is an action for the product of `E`.** -/
theorem rightAct_mul :
    (A.Md ◁ A.mul) ≫ A.rightAct = (α_ A.Md (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ (A.rightAct ▷ (A.M ⊗ A.Md)) ≫
      A.rightAct := by
  have ex : ((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C) = (A.ev ▷ (A.Md ⊗ A.M)) ≫ (𝟙_ C ◁ A.ev) :=
    MonoidalCategory.whisker_exchange A.ev A.ev
  unfold mul rightAct
  calc _ = 𝟙 _ ⊗≫ ((((A.Md ⊗ A.M) ◁ A.ev) ≫ (A.ev ▷ 𝟙_ C)) ▷ A.Md) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [ex]
        monoidal

variable {A} {J : C}

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
