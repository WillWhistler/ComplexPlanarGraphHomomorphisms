module

public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Record.MiddleCut
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The genuine dual pieces act by the positions of their pieces (Section 15)

Theorem 15.20 (the genuine dual reader on a dual pair is the mate
`(cap_b ⊗ 1)(1 ⊗ Θ ⊗ 1)(1 ⊗ cup_b)` of the reader), Lemma 15.17.

The mate of a map is antimultiplicative (`comp_rightAdjointMate`), so a law `P ≫ T = [p] P` of a piece gives
`Tᘁ ≫ Pᘁ = [p] Pᘁ` on the dual (`mate_comp_eq_ite`). With a contravariant dagger, a self-adjoint dual piece
`P' = Pᘁ` is acted on by `T' = (Tᘁ)†` with the same diagonal reading: `P' ≫ T' = [p] P'`
(`dual_piece_comp_eq_ite`, and at the opened words with their dagger `word_dual_piece_comp_eq_ite`). So the diagonal
laws of the genuine dual pieces come from those of the slot pieces, with no reading of the carried fibres.

At the opened words the cup and the cap of a letter, with their snake identities, are an exact pairing of the letter
with its dual (`RecordDatum.wordLetterPairing`), and the reading of the mate of a map on a letter is the right adjoint
mate of its reading for this pairing (`RecordDatum.wordRd_mateLetter`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Mates

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- **The mate of zero is zero.** -/
theorem rightAdjointMate_zero' {X Y : C} [HasRightDual X] [HasRightDual Y] : (0 : X ⟶ Y)ᘁ = 0 := by
  simp [rightAdjointMate]

/-- **A diagonal law of a piece passes to the mates**: `P ≫ T = [p] P` gives `Tᘁ ≫ Pᘁ = [p] Pᘁ`. -/
theorem mate_comp_eq_ite {X : C} [HasRightDual X] {P T : X ⟶ X} (p : Prop) [Decidable p]
    (h : P ≫ T = if p then P else 0) : Tᘁ ≫ Pᘁ = if p then Pᘁ else 0 := by
  rw [← comp_rightAdjointMate, h]
  split_ifs
  · rfl
  · exact rightAdjointMate_zero'

/-- **A self-adjoint dual piece has the diagonal law of its piece** (Section 15): for a contravariant
`adj` zero at zero, if `P' = Pᘁ`, `adj P' = P'` and `T' = adj (Tᘁ)`, then `P ≫ T = [p] P` gives
`P' ≫ T' = [p] P'`. -/
theorem dual_piece_comp_eq_ite {X : C} [HasRightDual X] (adj : ∀ {A B : C}, (A ⟶ B) → (B ⟶ A))
    (hadj : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), adj (f ≫ g) = adj g ≫ adj f)
    (hadj0 : adj (0 : Xᘁ ⟶ Xᘁ) = 0) {P T : X ⟶ X} {P' T' : Xᘁ ⟶ Xᘁ} (hP' : P' = Pᘁ) (hsa : adj P' = P')
    (hT' : T' = adj (Tᘁ)) (p : Prop) [Decidable p] (h : P ≫ T = if p then P else 0) :
    P' ≫ T' = if p then P' else 0 := by
  have hm := mate_comp_eq_ite p h
  rw [← hP'] at hm
  have e : P' ≫ T' = adj (Tᘁ ≫ P') := by rw [hadj, hsa, hT']
  rw [e, hm]
  split_ifs
  · exact hsa
  · exact hadj0

end Mates

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A self-adjoint dual piece of the opened words has the diagonal law of its piece**, for the dagger of the
opened words (Section 15). -/
theorem word_dual_piece_comp_eq_ite {X : WordCat laws} [HasRightDual X] {P T : X ⟶ X} {P' T' : Xᘁ ⟶ Xᘁ}
    (hP' : P' = Pᘁ) (hsa : (wordDagger laws).adjoint P' = P') (hT' : T' = (wordDagger laws).adjoint (Tᘁ))
    (p : Prop) [Decidable p] (h : P ≫ T = if p then P else 0) : P' ≫ T' = if p then P' else 0 :=
  dual_piece_comp_eq_ite (fun f => (wordDagger laws).adjoint f) (fun f g => (wordDagger laws).adjoint_comp f g)
    (map_zero _) hP' hsa hT' p h

/-- **The cup and the cap of a letter are an exact pairing of the letter with its dual** at the opened words, given
their snake identities. -/
abbrev wordLetterPairing (b : Fin R.letters)
    (h1 : (⟨[R.dual b]⟩ : WordCat laws) ◁ wordRd laws (ocup laws b) ≫
      (α_ (⟨[R.dual b]⟩ : WordCat laws) ⟨[b]⟩ ⟨[R.dual b]⟩).inv ≫ wordRd laws (ocap laws b) ▷ ⟨[R.dual b]⟩ =
      (ρ_ _).hom ≫ (λ_ _).inv)
    (h2 : wordRd laws (ocup laws b) ▷ (⟨[b]⟩ : WordCat laws) ≫
      (α_ (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩ ⟨[b]⟩).hom ≫ (⟨[b]⟩ : WordCat laws) ◁ wordRd laws (ocap laws b) =
      (λ_ _).hom ≫ (ρ_ _).inv) :
    ExactPairing (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩ where
  coevaluation' := wordRd laws (ocup laws b)
  evaluation' := wordRd laws (ocap laws b)
  coevaluation_evaluation' := h1
  evaluation_coevaluation' := h2

/-- **The reading of the mate of a map on a letter is its right adjoint mate** (Section 15), for an exact pairing of
the letter with its dual by the reading of its cup and its cap. -/
theorem wordRd_mateLetter (b : Fin R.letters) (P : ExactPairing (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩)
    (hη : P.coevaluation' = wordRd laws (ocup laws b)) (hε : P.evaluation' = wordRd laws (ocap laws b))
    {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    letI : HasRightDual (⟨[b]⟩ : WordCat laws) := ⟨⟨[R.dual b]⟩⟩
    wordRd laws (mateLetter laws b Θ) = rightAdjointMate (wordRd laws Θ) := by
  let _ : HasRightDual (⟨[b]⟩ : WordCat laws) := ⟨⟨[R.dual b]⟩⟩
  unfold mateLetter
  rw [wordRd_ocast, wordRd_ocomp laws _ (obimod_ocast _ _ (obimod_otensor (obimod_ocap laws b) (obimod_oid laws _))),
    wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws b)))
      (obimod_otensor (obimod_oid laws _) (obimod_otensor hΘ (obimod_oid laws _))),
    wordRd_ocast, wordRd_ocast, wordRd_otensor laws (obimod_oid laws _) (obimod_ocup laws b),
    wordRd_otensor laws (obimod_oid laws _) (obimod_otensor hΘ (obimod_oid laws _)),
    wordRd_otensor laws hΘ (obimod_oid laws _), wordRd_otensor laws (obimod_ocap laws b) (obimod_oid laws _),
    wordRd_oid]
  · unfold rightAdjointMate
    have e1 : (η_ (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩) = wordRd laws (ocup laws b) := hη
    have e2 : (ε_ (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩) = wordRd laws (ocap laws b) := hε
    change _ = (ρ_ _).inv ≫ _ ◁ (η_ (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩) ≫ _ ◁ wordRd laws Θ ▷ _ ≫
      (α_ _ _ _).inv ≫ (ε_ (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩) ▷ _ ≫ (λ_ _).hom
    rw [e1, e2]
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    have hρ : (ρ_ (⟨[R.dual b]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
    have hα : (α_ (⟨[R.dual b]⟩ : WordCat laws) ⟨[b]⟩ ⟨[R.dual b]⟩).inv = 𝟙 _ := rfl
    have hlu : (λ_ (⟨[R.dual b]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
    rw [hρ, hα, hlu]
    simp only [Category.id_comp, Category.comp_id]
  · exact obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_otensor hΘ (obimod_oid laws _)))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws b)))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
