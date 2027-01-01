module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedPairs
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The mates of the fused block actions (Section 15)

Theorem 15.20 and Lemma 15.17 (the genuine dual piece of a
slot is the mate of its piece).

The fused pair word `Z = [x, y]` of a side is paired with itself by the nested pairing, the tensor product of the
pairings of its two letters (`RecordDatum.fusedSelfPairing`). For this pairing the mate of a map acting on the first
letter acts on the second one by the mate of the map, and conversely (`rightAdjointMate_whiskerRight_tensor`,
`rightAdjointMate_whiskerLeft_tensor`). The left fused action of the cut unit of a block acts on the letter `d` of
the pair, the right one on the letter `dᵛ` (`RecordVacua.fusedLactT_eq`, `RecordVacua.fusedRactT_eq`; on the side
`false` after the passage of the unit cut by the block). So when the adjoint of the mate of the left letter action of
each block is the right letter action of a block, and conversely (`RecordVacua.HostMirror`), the adjoint of the mate
of each left fused action is a right fused action on the same word, and conversely
(`RecordVacua.fusedBlockMatesAt_of_hostMirror`): the own pair `(i, j)` of a piece becomes `(j', i')` for its genuine
dual piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Mates

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A map bending like the mate is the mate**: `g ▷ X ≫ ε = Xᘁ ◁ f ≫ ε` gives `g = fᘁ`. -/
theorem eq_rightAdjointMate_of_evaluation {X : C} [HasRightDual X] {f : X ⟶ X} {g : Xᘁ ⟶ Xᘁ}
    (h : g ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ f ≫ ε_ X Xᘁ) : g = fᘁ := by
  have h1 := tensorRightHomEquiv_whiskerRight_comp_evaluation (X := X) g
  rw [h, tensorRightHomEquiv_whiskerLeft_comp_evaluation] at h1
  exact (cancel_mono _).1 h1.symm

variable {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]

/-- The evaluation of the tensor product of two pairings. -/
theorem evaluation_tensor :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = 𝟙 _ ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ ε_ X₂ Y₂ := rfl

/-- **A map on the first factor bends to the second factor** for the tensor product of two pairings. -/
theorem whiskerLeft_evaluation_tensor {f : X₁ ⟶ X₁} {m : Y₁ ⟶ Y₁}
    (hm : m ▷ X₁ ≫ ε_ X₁ Y₁ = Y₁ ◁ f ≫ ε_ X₁ Y₁) :
    (Y₂ ◁ m) ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (Y₂ ⊗ Y₁) ◁ (f ▷ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  rw [evaluation_tensor]
  calc _ = 𝟙 _ ⊗≫ Y₂ ◁ ((m ▷ X₁ ≫ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ Y₂ ◁ ((Y₁ ◁ f ≫ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by rw [hm]
    _ = _ := by monoidal

/-- **A map on the second factor bends to the first factor** for the tensor product of two pairings. -/
theorem whiskerRight_evaluation_tensor {g : X₂ ⟶ X₂} {m : Y₂ ⟶ Y₂}
    (hm : m ▷ X₂ ≫ ε_ X₂ Y₂ = Y₂ ◁ g ≫ ε_ X₂ Y₂) :
    (m ▷ Y₁) ▷ (X₁ ⊗ X₂) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (Y₂ ⊗ Y₁) ◁ (X₁ ◁ g) ≫ ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) := by
  rw [evaluation_tensor]
  calc _ = 𝟙 _ ⊗≫ (m ▷ (Y₁ ⊗ X₁) ≫ Y₂ ◁ ε_ X₁ Y₁) ▷ X₂ ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ ε_ X₁ Y₁ ≫ m ▷ 𝟙_ C) ▷ X₂ ⊗≫ ε_ X₂ Y₂ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ ε_ X₁ Y₁) ▷ X₂ ⊗≫ (m ▷ X₂ ≫ ε_ X₂ Y₂) := by monoidal
    _ = 𝟙 _ ⊗≫ (Y₂ ◁ ε_ X₁ Y₁) ▷ X₂ ⊗≫ (Y₂ ◁ g ≫ ε_ X₂ Y₂) := by rw [hm]
    _ = 𝟙 _ ⊗≫ ((Y₂ ◁ ε_ X₁ Y₁) ▷ X₂ ≫ (Y₂ ⊗ 𝟙_ C) ◁ g) ⊗≫ ε_ X₂ Y₂ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Y₂ ⊗ (Y₁ ⊗ X₁)) ◁ g ≫ (Y₂ ◁ ε_ X₁ Y₁) ▷ X₂) ⊗≫ ε_ X₂ Y₂ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- **The mate of a map on the first factor** for the tensor product of two pairings: `(f ▷ X₂)ᘁ = Y₂ ◁ fᘁ`. -/
theorem rightAdjointMate_whiskerRight_tensor (f : X₁ ⟶ X₁) :
    letI : HasRightDual X₁ := ⟨Y₁⟩
    letI : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
    (f ▷ X₂)ᘁ = Y₂ ◁ fᘁ := by
  let _ : HasRightDual X₁ := ⟨Y₁⟩
  let _ : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
  exact (eq_rightAdjointMate_of_evaluation (whiskerLeft_evaluation_tensor (rightAdjointMate_comp_evaluation f))).symm

/-- **The mate of a map on the second factor** for the tensor product of two pairings: `(X₁ ◁ g)ᘁ = gᘁ ▷ Y₁`. -/
theorem rightAdjointMate_whiskerLeft_tensor (g : X₂ ⟶ X₂) :
    letI : HasRightDual X₂ := ⟨Y₂⟩
    letI : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
    (X₁ ◁ g)ᘁ = gᘁ ▷ Y₁ := by
  let _ : HasRightDual X₂ := ⟨Y₂⟩
  let _ : HasRightDual (X₁ ⊗ X₂) := ⟨Y₂ ⊗ Y₁⟩
  exact (eq_rightAdjointMate_of_evaluation (whiskerRight_evaluation_tensor (rightAdjointMate_comp_evaluation g))).symm

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The nested pairing of a fused pair word with itself**: the tensor product of a pairing of `d` with `dᵛ` and a
pairing of `dᵛ` with `d`, on `[d, dᵛ]` (side `true`) and on `[dᵛ, d]` (side `false`). -/
@[instance_reducible]
def fusedSelfPairing (d : Fin R.letters) (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩)
    (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) :
    ∀ b : Bool, ExactPairing (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟨[fusedX R d b, fusedY R d b]⟩
  | true => @ExactPairing.tensor _ _ _ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ⟨[R.dual d]⟩ ⟨[d]⟩ P₁ P₂
  | false => @ExactPairing.tensor _ _ _ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ⟨[d]⟩ ⟨[R.dual d]⟩ P₂ P₁

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (ξ : L.K)

variable {X d hdd ξ}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
