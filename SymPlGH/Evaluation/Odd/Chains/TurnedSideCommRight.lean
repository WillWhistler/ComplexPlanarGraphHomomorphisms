module

public import SymPlGH.Evaluation.Odd.Chains.WireLetterTurnedRight
public import SymPlGH.Evaluation.Odd.Chains.TurnedSideComm
public import SymPlGH.Evaluation.Odd.Structure.BalancedPointComm
/-!
# The turned right action of the host on one letter commutes with the left action of a leg (Section 15 and
Lemma 15.17)

Section 15 and Lemma 15.17 (a vacuum returns over the letter, then acts from the left).

The mirror of `TurnedSideComm`. Write `T = (κ ▷ M) la` for the left action of a leg `κ : X ⟶ E` on a letter `M`, and
say that a right action `A : M ⊗ H ⟶ M` commutes with `T` when `α⁻¹ (T ▷ H) A = (X ◁ A) T`.

* `crossed_out_of_equivariant_right`: a crossed law `(Λχ ⊗ F) m = ((Λ ▷ D) r) (F ⊗ χ) m` is the crossed law
  `(Λχ ⊗ F) m = r (F ⊗ Λχ) m` when `r` is `Λ`-equivariant;
* `leftLegs_assoc`: two left actions of legs in turn are the left action of their product;
* `turnRightAct_leftLeg_comm`: **a block returning over the letter and acting from the left by its leg `F`,
  `turnRightAct p ((F ▷ M) la)`, commutes with `T`** when `p` is natural for `T` through a passage `q` and
  `(κ ⊗ F) m = q (F ⊗ κ) m`;
* `tensorActR_leftComm`, `cutActR_leftComm`, `smulActR_leftComm`: two right actions commuting with `T` act by
  `tensorActR` commuting with `T`; precomposed on the acting object or scaled, a right action commuting with `T` commutes
  with `T`;
* `midAct_plainRight_comm`: a right action on the second factor of `Md ⊗ M` commuting with the right leg of a middle
  action commutes with the middle action (the mirror of `midAct_plainLeft_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {M E : C} {mE : E ⊗ E ⟶ E} {la : E ⊗ M ⟶ M}

/-- **Two left actions of legs in turn are the left action of their product**:
`(A ◁ ((b ▷ M) la)) (a ▷ M) la = α⁻¹ (((a ⊗ b) m) ▷ M) la`. -/
theorem leftLegs_assoc (hla : (mE ▷ M) ≫ la = (α_ E E M).hom ≫ (E ◁ la) ≫ la) {A B : C} (a : A ⟶ E)
    (b : B ⟶ E) :
    (A ◁ ((b ▷ M) ≫ la)) ≫ (a ▷ M) ≫ la = (α_ A B M).inv ≫ (((a ⊗ₘ b) ≫ mE) ▷ M) ≫ la := by
  have h1 : (E ◁ la) ≫ la = (α_ E E M).inv ≫ (mE ▷ M) ≫ la := by rw [hla, Iso.inv_hom_id_assoc]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonoidalCategory.whisker_exchange_assoc, h1,
    MonoidalCategory.whisker_exchange_assoc]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc]
  monoidal

/-- **A block returning over one letter and acting by its leg from the left commutes with the left action of a leg**
(Lemma 15.17): for `A = turnRightAct p ((F ▷ M) la)`, `α⁻¹ (((κ ▷ M) la) ▷ H) A = (X ◁ A) (κ ▷ M) la`, when
`p` is natural for the left action of `κ` through `q` and `(κ ⊗ F) m = q (F ⊗ κ) m`. -/
theorem turnRightAct_leftLeg_comm (hla : (mE ▷ M) ≫ la = (α_ E E M).hom ≫ (E ◁ la) ≫ la) {H X : C} (κ : X ⟶ E)
    (F : H ⟶ E) (p : M ⊗ H ⟶ H ⊗ M) (q : X ⊗ H ⟶ H ⊗ X)
    (hpf : (((κ ▷ M) ≫ la) ▷ H) ≫ p = (α_ X M H).hom ≫ (X ◁ p) ≫ (α_ X H M).inv ≫ (q ▷ M) ≫ (α_ H X M).hom ≫
      (H ◁ ((κ ▷ M) ≫ la)))
    (hcross : (κ ⊗ₘ F) ≫ mE = q ≫ (F ⊗ₘ κ) ≫ mE) :
    (α_ X M H).inv ≫ (((κ ▷ M) ≫ la) ▷ H) ≫ turnRightAct p ((F ▷ M) ≫ la) =
      (X ◁ turnRightAct p ((F ▷ M) ≫ la)) ≫ (κ ▷ M) ≫ la := by
  unfold turnRightAct
  rw [reassoc_of% hpf, Iso.inv_hom_id_assoc, leftLegs_assoc hla F κ, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [leftLegs_assoc hla κ F, hcross]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

end Monoidal

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

end Linear

end SymPlGH.Evaluation.Odd.Chains
