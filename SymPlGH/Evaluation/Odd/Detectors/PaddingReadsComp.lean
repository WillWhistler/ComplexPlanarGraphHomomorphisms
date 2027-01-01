module

public import SymPlGH.Evaluation.Odd.Detectors.PaddingReads

/-!
# Composites of read maps, and a map determined by its reading (Lemma 15.16)

Lemma 15.16 and its proof, the padding (the free presentations of the probe through the pads
`M := pW`, `H := Wᵛ p`, which are faithful by Lemma 15.17 and cancel), and the cancellation through cut carriers.

For padded presentations `Pr` of an object `X`:

* `readsL_comp`: **the left presentations read a composite as the composite of the readings**;
* `eq_of_readsL`: **two maps read as one coordinate map are equal**: the coordinate reading is faithful and the two
  pads cancel (Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace PaddingPresentations

variable {κ : PadCoordReading d} {M H : C}

/-- **The left presentations read a composite as the composite of the readings.** -/
theorem readsL_comp {X : C} {Pr : PaddingPresentations κ M H X} {φ ψ : X ⟶ X} {Φ Ψ : Pr.Xo ⟶ Pr.Xo}
    (hφ : Pr.ReadsL φ Φ) (hψ : Pr.ReadsL ψ Ψ) : Pr.ReadsL (φ ≫ ψ) (Φ ≫ Ψ) := by
  intro A
  have e : κ.map ((M ◁ ((φ ≫ ψ) ▷ A)) ▷ H) = κ.map ((M ◁ (φ ▷ A)) ▷ H) ≫ κ.map ((M ◁ (ψ ▷ A)) ▷ H) := by
    rw [κ.map_pad_comp, comp_whiskerRight]
  rw [e, hφ A, hψ A, comp_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Two maps read as one coordinate map are equal** (Lemma 15.16: the coordinate reading is faithful and the pads
cancel). -/
theorem eq_of_readsL {X : C} {Pr : PaddingPresentations κ M H X} {φ φ' : X ⟶ X} {Φ : Pr.Xo ⟶ Pr.Xo}
    (h : Pr.ReadsL φ Φ) (h' : Pr.ReadsL φ' Φ) : φ = φ' := by
  have e := Pr.left_cancel (Pr.right_cancel (κ.map_injective ((h (𝟙_ C)).trans (h' (𝟙_ C)).symm)))
  rw [MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id] at e
  simpa only [Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] using e

end PaddingPresentations

end SymPlGH.Evaluation.Odd.Detectors
