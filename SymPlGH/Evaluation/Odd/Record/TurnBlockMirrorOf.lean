module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedMirrorPerm
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The mirror of the turned block actions from the mirrors of the passages and the charts (Lemma 15.17)

Lemma 15.17 (the block is brought past the letter by its passage and acts through its chart on the
middle pair; its mate on the dual pair is obtained by bending through the cup of the pair; turning the right action
uses the mate of the passage).

The turned right action of a block on `dᵛ` returns over `dᵛ` by the adjoint passage, then acts through its chart and
the cap of the middle pair with `dᵛ`; the turned left action on `d` passes `d`, then acts through its chart and the cap
of `d` with the middle pair. The adjoint of the mate is covariant and monoidal, takes the associator to the inverse
associator and the right unitor to the left unitor, and fixes the cap of a standard pairing. So when the adjoint of the
mate of the adjoint passage of each block over `dᵛ` is the passage of the other block through `d`, and the adjoint of
the mate of the chart of each block is the chart of the other block, the turned block actions are mirrors of each
other (`turnBlock_mirror`, `RecordDatum.RecordVacua.turnBlockMirror_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

section Mates

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The right unitor bends to the inverse left unitor** through the cap of a pairing with the unit pairing. -/
theorem rightUnitor_evaluation_tensor {X Y : C} [ExactPairing X Y] :
    (λ_ Y).inv ▷ (X ⊗ 𝟙_ C) ≫ ε_ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) = Y ◁ (ρ_ X).hom ≫ ε_ X Y := by
  rw [ExactPairing.tensor_evaluation]
  have e : (ε_ (𝟙_ C) (𝟙_ C) : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [e]
  monoidal

variable [Preadditive C] [Linear ℂ C] (dg : MonoidalDagger C)

/-- **The adjoint of the mate of the right unitor** is the left unitor. -/
theorem mateAdjoint_rightUnitor_hom {X Y : C} (p : ExactPairing X Y) :
    mateAdjoint dg (@ExactPairing.tensor C _ _ _ _ _ _ p exactPairingUnit) p (ρ_ X).hom = (λ_ Y).hom := by
  unfold mateAdjoint
  rw [← (@eq_rightAdjointMate_of_evaluation_hom C _ _ (X ⊗ 𝟙_ C) X
    (@HasRightDual.mk C _ _ _ (𝟙_ C ⊗ Y) (@ExactPairing.tensor C _ _ _ _ _ _ p exactPairingUnit))
    (@HasRightDual.mk C _ _ _ Y p) _ _ (@rightUnitor_evaluation_tensor C _ _ X Y p)), ← dg.adjoint_leftUnitor,
    dg.adjoint_adjoint]

set_option hygiene false in
local notation:70 a " ⊠ " b:71 => @ExactPairing.tensor C _ _ _ _ _ _ a b

/-- **The mirror of a turned block action** (Lemma 15.17): for pairings `P₁` of `D` with `E` and `P₂` of `E`
with `D`, the cup of `P₁` adjoint to the cap of `P₂`, and a self-pairing of a block `B`, the adjoint of the mate of the
turned right action `A ≫ (F ▷ E) ≫ α ≫ (E ◁ ε₂) ≫ ρ` on `E` is the turned left action
`A' ≫ (D ◁ F') ≫ α⁻¹ ≫ (ε₂ ▷ D) ≫ λ` on `D`, when the adjoint of the mate of the passage `A` is `A'` and that of the
chart `F` is `F'`. -/
theorem turnBlock_mirror {D E B : C} (P₁ : ExactPairing D E) (P₂ : ExactPairing E D) (pB : ExactPairing B B)
    (A : E ⊗ B ⟶ B ⊗ E) (A' : B ⊗ D ⟶ D ⊗ B) (F F' : B ⟶ E ⊗ D)
    (hA : mateAdjoint dg (P₂ ⊠ pB) (pB ⊠ P₂) A = A') (hF : mateAdjoint dg pB (P₂ ⊠ P₁) F = F')
    (hη : dg.adjoint P₁.coevaluation' = P₂.evaluation') :
    mateAdjoint dg (P₂ ⊠ pB) P₂ (A ≫ F ▷ E ≫ (α_ E D E).hom ≫ E ◁ P₂.evaluation' ≫ (ρ_ E).hom) =
      A' ≫ D ◁ F' ≫ (α_ D E D).inv ≫ P₂.evaluation' ▷ D ≫ (λ_ D).hom := by
  rw [mateAdjoint_comp dg (P₂ ⊠ pB) (pB ⊠ P₂) P₂, mateAdjoint_comp dg (pB ⊠ P₂) ((P₂ ⊠ P₁) ⊠ P₂) P₂,
    mateAdjoint_comp dg ((P₂ ⊠ P₁) ⊠ P₂) (P₂ ⊠ (P₁ ⊠ P₂)) P₂,
    mateAdjoint_comp dg (P₂ ⊠ (P₁ ⊠ P₂)) (P₂ ⊠ exactPairingUnit) P₂, hA,
    mateAdjoint_whiskerRight' dg pB (P₂ ⊠ P₁) P₂ F, hF, mateAdjoint_associator_hom dg P₂ P₁ P₂,
    mateAdjoint_whiskerLeft' dg P₂ (P₁ ⊠ P₂) exactPairingUnit P₂.evaluation', mateAdjoint_evaluation dg P₂ P₁ hη,
    mateAdjoint_rightUnitor_hom dg P₂]

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

open scoped Notation.𝔻_𝔼 Notation.𝔹 Notation.n

/-- **The turned right action of a block on `dᵛ`, read**: the adjoint passage, the chart beside `dᵛ`, and the cap of
the middle pair with `dᵛ`. -/
theorem wordRd_turnDv_eq (hB : B.Obimod) (P₂ : ExactPairing 𝔼 𝔻)
    (hε₂ : P₂.evaluation' = wordRd laws (capDual laws d B.hdd)) (v : X.V) (b : Bool) :
    (wordRd laws (B.turnDv v b) : 𝔼 ⊗ 𝔹 ⟶ 𝔼) =
      (wordDagger laws).adjoint (wordRd laws (B.passDv v b) : 𝔹 ⊗ 𝔼 ⟶ 𝔼 ⊗ 𝔹) ≫
        (wordRd laws (B.chart v b) : 𝔹 ⟶ 𝔼 ⊗ 𝔻) ▷ 𝔼 ≫ (α_ 𝔼 𝔻 𝔼).hom ≫ 𝔼 ◁ P₂.evaluation' ≫ (ρ_ 𝔼).hom := by
  unfold BlockLetterActs.turnDv
  rw [wordRd_ocomp laws (obimod_oadj laws (hB.passDv v b)) (obimod_actDv hB v b), wordRd_oadj laws (hB.passDv v b)]
  unfold BlockLetterActs.actDv
  rw [wordRd_ocomp laws (obimod_otensor (hB.chart v b) (obimod_oid laws _)) (obimod_leftActDv d B.hdd),
    wordRd_otensor laws (hB.chart v b) (obimod_oid laws _), wordRd_oid]
  unfold leftActDv
  rw [wordRd_otensor laws (obimod_oid laws _) (obimod_capDual d B.hdd), wordRd_oid, ← hε₂,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  have e1 : (α_ 𝔼 𝔻 𝔼).hom = 𝟙 _ := rfl
  have e2 : (ρ_ 𝔼).hom = 𝟙 _ := rfl
  rw [e1, e2, Category.comp_id]
  erw [Category.id_comp]

/-- **The turned left action of a block on `d`, read**: the passage, the chart beside `d`, and the cap of `d` with the
middle pair. -/
theorem wordRd_turnD_eq (hB : B.Obimod) (P₂ : ExactPairing 𝔼 𝔻)
    (hε₂ : P₂.evaluation' = wordRd laws (capDual laws d B.hdd)) (v : X.V) (b : Bool) :
    (wordRd laws (B.turnD v b) : 𝔹 ⊗ 𝔻 ⟶ 𝔻) =
      (wordRd laws (B.passD v b) : 𝔹 ⊗ 𝔻 ⟶ 𝔻 ⊗ 𝔹) ≫ 𝔻 ◁ (wordRd laws (B.chart v b) : 𝔹 ⟶ 𝔼 ⊗ 𝔻) ≫
        (α_ 𝔻 𝔼 𝔻).inv ≫ P₂.evaluation' ▷ 𝔻 ≫ (λ_ 𝔻).hom := by
  unfold BlockLetterActs.turnD
  rw [wordRd_ocomp laws (hB.passD v b) (obimod_actD hB v b)]
  unfold BlockLetterActs.actD
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (hB.chart v b)) (obimod_rightActD d B.hdd),
    wordRd_otensor laws (obimod_oid laws _) (hB.chart v b), wordRd_oid]
  unfold rightActD
  rw [wordRd_otensor laws (obimod_capDual d B.hdd) (obimod_oid laws _), wordRd_oid, ← hε₂,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  have e1 : (α_ 𝔻 𝔼 𝔻).inv = 𝟙 _ := rfl
  have e2 : (λ_ 𝔻).hom = 𝟙 _ := rfl
  rw [e1, e2, Category.comp_id]
  erw [Category.id_comp]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
