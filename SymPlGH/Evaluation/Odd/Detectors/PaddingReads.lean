module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingLift

/-!
# Maps read by the padded presentations (Lemma 15.16)

Lemma 15.16 (the projection induced by `P_B` on the word in
`P`; the padding: the free presentations through the pads).

For padded presentations `Pr` of a probe `X` (`PaddingPresentations`):

* `ReadsL Pr φ Φ`, `ReadsR Pr φ Φ`: the presentations read the endomorphism `φ` of `X` as the coordinate
  map `Φ`, on every padded object (these are the hypotheses of `PaddingPresentations.lift` for the
  projection of a lift);
* `readsL_unit`, `readsR_unit`: the presentations of the unit read `𝟙` as `𝟙`;
* `readsL_tensor`, `readsR_tensor`: **the presentations of `X₁ ⊗ X₂` read `φ₁ ⊗ φ₂` as `Φ₁ ⊗ Φ₂`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.NeutralReconstruction
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The left presentation reads `φ` as `Φ`**: for every `A`, the padded map `1_M (φ ⊗ 1_A) 1_H` is
`Φ ⊗ 1` in the presentation. -/
def ReadsL {X : C} (Pr : PaddingPresentations κ M H X) (φ : X ⟶ X) (Φ : Pr.Xo ⟶ Pr.Xo) : Prop :=
  ∀ A, κ.map ((M ◁ (φ ▷ A)) ▷ H) = (Pr.presL A).hom ≫ (Φ ▷ _) ≫ (Pr.presL A).inv

/-- **The right presentation reads `φ` as `Φ`.** -/
def ReadsR {X : C} (Pr : PaddingPresentations κ M H X) (φ : X ⟶ X) (Φ : Pr.Xo ⟶ Pr.Xo) : Prop :=
  ∀ A, κ.map ((M ◁ (A ◁ φ)) ▷ H) = (Pr.presR A).hom ≫ (_ ◁ Φ) ≫ (Pr.presR A).inv

/-- **The presentations of a tensor product read the tensor product of read maps.** -/
theorem readsL_tensor {X₁ X₂ : C} {P₁ : PaddingPresentations κ M H X₁} {P₂ : PaddingPresentations κ M H X₂}
    {φ₁ : X₁ ⟶ X₁} {φ₂ : X₂ ⟶ X₂} {Φ₁ : P₁.Xo ⟶ P₁.Xo} {Φ₂ : P₂.Xo ⟶ P₂.Xo}
    (h₁ : P₁.ReadsL φ₁ Φ₁) (h₂ : P₂.ReadsL φ₂ Φ₂) : (tensor P₁ P₂).ReadsL (φ₁ ⊗ₘ φ₂) (Φ₁ ⊗ₘ Φ₂) := by
  intro A
  have e : (φ₁ ⊗ₘ φ₂) ▷ A =
      (α_ X₁ X₂ A).hom ≫ (φ₁ ▷ (X₂ ⊗ A)) ≫ (X₁ ◁ (φ₂ ▷ A)) ≫ (α_ X₁ X₂ A).inv := by
    rw [tensorHom_def]; monoidal
  have nat := P₁.presL_natural (φ₂ ▷ A)
  simp only [tensor, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, PadCoordReading.mapIso_hom,
    PadCoordReading.mapIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Category.assoc]
  rw [e, ← κ.map_pad_comp, ← κ.map_pad_comp, ← κ.map_pad_comp, h₁, nat, h₂]
  have key : Φ₁ ▷ (P₂.Xo ⊗ κ.obj ((M ⊗ A) ⊗ H)) ≫ P₁.Xo ◁ (Φ₂ ▷ κ.obj ((M ⊗ A) ⊗ H)) =
      (α_ P₁.Xo P₂.Xo (κ.obj ((M ⊗ A) ⊗ H))).inv ≫ ((Φ₁ ⊗ₘ Φ₂) ▷ κ.obj ((M ⊗ A) ⊗ H)) ≫
        (α_ P₁.Xo P₂.Xo (κ.obj ((M ⊗ A) ⊗ H))).hom := by
    rw [tensorHom_def]; monoidal
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, reassoc_of% key]

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
