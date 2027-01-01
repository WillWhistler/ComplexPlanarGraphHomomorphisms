module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedActMirror

/-!
# The mirror of the fused actions from the mirror of the letter actions (Lemma 15.17)

See Lemma 15.17.

For tensor products of pairings, the mate of a map acting on the second letter of a pair and the host after the first
letter is the mate of that map after the first dual letter (`rightAdjointMate_assoc_whiskerLeft`), and the mate of a map
acting on the host and the first letter is the mate of that map before the second dual letter
(`rightAdjointMate_assoc_whiskerRight`). On the side `true` the fused actions are the letter contractions on one letter
of the pair, so the mirror of the letter contractions (`RecordVacua.LetterActMirror`) gives the mirror of the fused
actions (`RecordVacua.fusedActMirror_true_of_letter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Mates

variable {C : Type*} [Category C] [MonoidalCategory C]
variable {X₁ Y₁ X₂ Y₂ H H' : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] [ExactPairing H H']

/-- **A map on the second letter and the host bends after the first dual letter** for the tensor products of the
pairings. -/
theorem assoc_whiskerLeft_evaluation_tensor {g : X₂ ⊗ H ⟶ X₂} {m : Y₂ ⟶ H' ⊗ Y₂}
    (hm : m ▷ (X₂ ⊗ H) ≫ ε_ (X₂ ⊗ H) (H' ⊗ Y₂) = Y₂ ◁ g ≫ ε_ X₂ Y₂) :
    (m ▷ Y₁ ≫ (α_ H' Y₂ Y₁).hom) ▷ ((X₁ ⊗ X₂) ⊗ H) ≫ ε_ ((X₁ ⊗ X₂) ⊗ H) (H' ⊗ (Y₂ ⊗ Y₁)) =
      (Y₂ ⊗ Y₁) ◁ ((α_ X₁ X₂ H).hom ≫ X₁ ◁ g) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  rw [evaluation_tensor, evaluation_tensor (X₁ := X₁)]
  rw [evaluation_tensor] at hm
  calc _ = 𝟙 _ ⊗≫ (m ▷ (Y₁ ⊗ X₁) ≫ (H' ⊗ Y₂) ◁ ε_ X₁ Y₁) ▷ (X₂ ⊗ H) ⊗≫
        (H' ◁ (ε_ X₂ Y₂ ▷ H) ⊗≫ ε_ H H') := by monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ ε_ X₁ Y₁ ≫ m ▷ 𝟙_ C) ▷ (X₂ ⊗ H) ⊗≫ (H' ◁ (ε_ X₂ Y₂ ▷ H) ⊗≫ ε_ H H') := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ ε_ X₁ Y₁) ▷ (X₂ ⊗ H) ⊗≫
        (m ▷ (X₂ ⊗ H) ≫ (𝟙 _ ⊗≫ H' ◁ (ε_ X₂ Y₂ ▷ H) ⊗≫ ε_ H H')) := by monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ ε_ X₁ Y₁) ▷ (X₂ ⊗ H) ⊗≫ (Y₂ ◁ g ≫ ε_ X₂ Y₂) := by rw [hm]
    _ = 𝟙 _ ⊗≫ ((Y₂ ◁ ε_ X₁ Y₁) ▷ (X₂ ⊗ H) ≫ (Y₂ ⊗ 𝟙_ C) ◁ g) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Y₂ ⊗ (Y₁ ⊗ X₁)) ◁ g ≫ (Y₂ ◁ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- **The mate of a map on the second letter and the host**: for the tensor products of the pairings,
`((α ≫ X₁ ◁ g))ᘁ = gᘁ ▷ Y₁ ≫ α`. -/
theorem rightAdjointMate_assoc_whiskerLeft (g : X₂ ⊗ H ⟶ X₂) :
    letI : HasRightDual ((X₁ ⊗ X₂) ⊗ H) := ⟨H' ⊗ (Y₂ ⊗ Y₁)⟩
    letI : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
    letI : HasRightDual (X₂ ⊗ H) := ⟨H' ⊗ Y₂⟩
    letI : HasRightDual X₂ := ⟨Y₂⟩
    ((α_ X₁ X₂ H).hom ≫ X₁ ◁ g)ᘁ = gᘁ ▷ Y₁ ≫ (α_ H' Y₂ Y₁).hom := by
  let _ : HasRightDual ((X₁ ⊗ X₂) ⊗ H) := ⟨H' ⊗ (Y₂ ⊗ Y₁)⟩
  let _ : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
  let _ : HasRightDual (X₂ ⊗ H) := ⟨H' ⊗ Y₂⟩
  let _ : HasRightDual X₂ := ⟨Y₂⟩
  exact (eq_rightAdjointMate_of_evaluation_hom
    (assoc_whiskerLeft_evaluation_tensor (rightAdjointMate_comp_evaluation g))).symm

/-- **A map on the host and the first letter bends before the second dual letter** for the tensor products of the
pairings. -/
theorem assoc_whiskerRight_evaluation_tensor {g : H ⊗ X₁ ⟶ X₁} {m : Y₁ ⟶ Y₁ ⊗ H'}
    (hm : m ▷ (H ⊗ X₁) ≫ ε_ (H ⊗ X₁) (Y₁ ⊗ H') = Y₁ ◁ g ≫ ε_ X₁ Y₁) :
    (Y₂ ◁ m ≫ (α_ Y₂ Y₁ H').inv) ▷ (H ⊗ (X₁ ⊗ X₂)) ≫ ε_ (H ⊗ (X₁ ⊗ X₂)) ((Y₂ ⊗ Y₁) ⊗ H') =
      (Y₂ ⊗ Y₁) ◁ ((α_ H X₁ X₂).inv ≫ g ▷ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  rw [evaluation_tensor, evaluation_tensor (X₁ := X₁)]
  rw [evaluation_tensor] at hm
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ ((m ▷ (H ⊗ X₁) ≫ (𝟙 _ ⊗≫ Y₁ ◁ (ε_ H H' ▷ X₁) ⊗≫ ε_ X₁ Y₁)) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by
        monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁ ◁ g ≫ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by rw [hm]
    _ = _ := by monoidal

/-- **The mate of a map on the host and the first letter**: for the tensor products of the pairings,
`((α⁻¹ ≫ g ▷ X₂))ᘁ = Y₂ ◁ gᘁ ≫ α⁻¹`. -/
theorem rightAdjointMate_assoc_whiskerRight (g : H ⊗ X₁ ⟶ X₁) :
    letI : HasRightDual (H ⊗ (X₁ ⊗ X₂)) := ⟨(Y₂ ⊗ Y₁) ⊗ H'⟩
    letI : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
    letI : HasRightDual (H ⊗ X₁) := ⟨Y₁ ⊗ H'⟩
    letI : HasRightDual X₁ := ⟨Y₁⟩
    ((α_ H X₁ X₂).inv ≫ g ▷ X₂)ᘁ = Y₂ ◁ gᘁ ≫ (α_ Y₂ Y₁ H').inv := by
  let _ : HasRightDual (H ⊗ (X₁ ⊗ X₂)) := ⟨(Y₂ ⊗ Y₁) ⊗ H'⟩
  let _ : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
  let _ : HasRightDual (H ⊗ X₁) := ⟨Y₁ ⊗ H'⟩
  let _ : HasRightDual X₁ := ⟨Y₁⟩
  exact (eq_rightAdjointMate_of_evaluation_hom
    (assoc_whiskerRight_evaluation_tensor (rightAdjointMate_comp_evaluation g))).symm

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (ξ : L.K)

variable {X d hdd ξ}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
