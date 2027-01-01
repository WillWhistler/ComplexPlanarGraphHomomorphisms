module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockMatesOf
public import SymPlGH.Evaluation.Odd.Record.PassageCap

/-!
# The letter pairings and the nested cup of a fused pair word (Lemma 15.17)

Lemma 15.17 (the pairs fused into letters, with the nested cups and caps of their words),
Lemma 15.17.

With the snake identities of a datum, the cup and the cap of a letter are an exact pairing of the letter with its
dual on the opened words (`RecordDatum.letterSnakePairing`). The evaluation of an exact pairing is determined by its
coevaluation (`evaluation_eq_of_coevaluation`), so two pairings with the same cup are equal
(`exactPairing_ext_of_coevaluation`). The cup of the nested pairing of a fused pair word, the tensor product of two
letter pairings, is the cup of the outer letter with the cup of the inner letter inside it
(`RecordDatum.fusedSelfPairing_coevaluation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

section Unique

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The evaluation of an exact pairing is determined by its coevaluation.** -/
theorem evaluation_eq_of_coevaluation {X Y : C} (P P' : ExactPairing X Y)
    (h : P.coevaluation' = P'.coevaluation') : P.evaluation' = P'.evaluation' := by
  have s1 := P'.evaluation_coevaluation'
  have s2 := P.coevaluation_evaluation'
  rw [← h] at s1
  calc P.evaluation'
      = 𝟙 _ ⊗≫ Y ◁ (P.coevaluation' ▷ X ≫ (α_ X Y X).hom ≫ X ◁ P'.evaluation') ⊗≫ P.evaluation' := by
        rw [s1]; monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ P.coevaluation') ▷ X ⊗≫ ((Y ⊗ X) ◁ P'.evaluation' ≫ P.evaluation' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ P.coevaluation') ▷ X ⊗≫ (P.evaluation' ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ P'.evaluation') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Y ◁ P.coevaluation' ≫ (α_ Y X Y).inv ≫ P.evaluation' ▷ Y) ▷ X ⊗≫ P'.evaluation' := by
        monoidal
    _ = P'.evaluation' := by rw [s2]; monoidal

/-- **Two exact pairings with the same coevaluation are equal.** -/
theorem exactPairing_ext_of_coevaluation {X Y : C} {P P' : ExactPairing X Y}
    (h : P.coevaluation' = P'.coevaluation') : P = P' := by
  have he := evaluation_eq_of_coevaluation P P' h
  cases P
  cases P'
  simp only at h he
  subst h he
  rfl

end Unique

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The cup and the cap of a letter are an exact pairing of the letter with its dual** on the opened words, by the
snake identities. -/
@[instance_reducible]
def letterSnakePairing (snake : R.Snake) (b : Fin R.letters) :
    ExactPairing (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩ where
  coevaluation' := wordRd laws (ocup laws b)
  evaluation' := wordRd laws (ocap laws b)
  coevaluation_evaluation' := by
    have e1 : wordRd laws (otensor laws (oid laws [R.dual b]) (ocup laws b) :
        R.OMap [R.dual b] [R.dual b, b, R.dual b]) = (⟨[R.dual b]⟩ : WordCat laws) ◁ wordRd laws (ocup laws b) := by
      have h := wordRd_otensor laws (obimod_oid laws [R.dual b]) (obimod_ocup laws b)
      rw [wordRd_oid] at h
      exact h
    have e2 : wordRd laws (otensor laws (ocap laws b) (oid laws [R.dual b]) :
        R.OMap [R.dual b, b, R.dual b] [R.dual b]) = wordRd laws (ocap laws b) ▷ (⟨[R.dual b]⟩ : WordCat laws) := by
      have h := wordRd_otensor laws (obimod_ocap laws b) (obimod_oid laws [R.dual b])
      rw [wordRd_oid] at h
      exact h
    have e3 : wordRd laws (ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]) :
          R.OMap [R.dual b, b, R.dual b] [R.dual b])
        (otensor laws (oid laws [R.dual b]) (ocup laws b) : R.OMap [R.dual b] [R.dual b, b, R.dual b])) =
        wordRd laws (otensor laws (oid laws [R.dual b]) (ocup laws b) : R.OMap [R.dual b] [R.dual b, b, R.dual b]) ≫
        wordRd laws (otensor laws (ocap laws b) (oid laws [R.dual b]) : R.OMap [R.dual b, b, R.dual b] [R.dual b]) :=
      wordRd_ocomp laws (obimod_otensor (obimod_oid laws [R.dual b]) (obimod_ocup laws b))
        (obimod_otensor (obimod_ocap laws b) (obimod_oid laws [R.dual b]))
    have s : ocomp laws (otensor laws (ocap laws b) (oid laws [R.dual b]) : R.OMap [R.dual b, b, R.dual b] [R.dual b])
        (otensor laws (oid laws [R.dual b]) (ocup laws b) : R.OMap [R.dual b] [R.dual b, b, R.dual b]) =
        oid laws [R.dual b] := snake_opened_right laws snake b
    rw [show (α_ (⟨[R.dual b]⟩ : WordCat laws) ⟨[b]⟩ ⟨[R.dual b]⟩).inv = 𝟙 _ from rfl,
      show (ρ_ (⟨[R.dual b]⟩ : WordCat laws)).hom = 𝟙 _ from rfl,
      show (λ_ (⟨[R.dual b]⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.id_comp, Category.id_comp, ← e1, ← e2,
      ← e3, s]
    exact wordRd_oid laws _
  evaluation_coevaluation' := by
    have e1 : wordRd laws (otensor laws (ocup laws b) (oid laws [b]) : R.OMap [b] [b, R.dual b, b]) =
        wordRd laws (ocup laws b) ▷ (⟨[b]⟩ : WordCat laws) := by
      have h := wordRd_otensor laws (obimod_ocup laws b) (obimod_oid laws [b])
      rw [wordRd_oid] at h
      exact h
    have e2 : wordRd laws (otensor laws (oid laws [b]) (ocap laws b) : R.OMap [b, R.dual b, b] [b]) =
        (⟨[b]⟩ : WordCat laws) ◁ wordRd laws (ocap laws b) := by
      have h := wordRd_otensor laws (obimod_oid laws [b]) (obimod_ocap laws b)
      rw [wordRd_oid] at h
      exact h
    have e3 : wordRd laws (ocomp laws (otensor laws (oid laws [b]) (ocap laws b) : R.OMap [b, R.dual b, b] [b])
        (otensor laws (ocup laws b) (oid laws [b]) : R.OMap [b] [b, R.dual b, b])) =
        wordRd laws (otensor laws (ocup laws b) (oid laws [b]) : R.OMap [b] [b, R.dual b, b]) ≫
        wordRd laws (otensor laws (oid laws [b]) (ocap laws b) : R.OMap [b, R.dual b, b] [b]) :=
      wordRd_ocomp laws (obimod_otensor (obimod_ocup laws b) (obimod_oid laws [b]))
        (obimod_otensor (obimod_oid laws [b]) (obimod_ocap laws b))
    have s : ocomp laws (otensor laws (oid laws [b]) (ocap laws b) : R.OMap [b, R.dual b, b] [b])
        (otensor laws (ocup laws b) (oid laws [b]) : R.OMap [b] [b, R.dual b, b]) = oid laws [b] :=
      snake_opened laws snake b
    rw [show (α_ (⟨[b]⟩ : WordCat laws) ⟨[R.dual b]⟩ ⟨[b]⟩).hom = 𝟙 _ from rfl,
      show (ρ_ (⟨[b]⟩ : WordCat laws)).inv = 𝟙 _ from rfl,
      show (λ_ (⟨[b]⟩ : WordCat laws)).hom = 𝟙 _ from rfl, Category.id_comp, Category.id_comp, ← e1, ← e2,
      ← e3, s]
    exact wordRd_oid laws _

variable {laws}

/-- **The cup of the nested pairing on the side `true`, categorically**: the cup of `d` with the cup of `dᵛ` inside
it. -/
theorem fusedSelfPairing_coevaluation_true' (d : Fin R.letters)
    (P₁ : ExactPairing (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩) (P₂ : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩) :
    (fusedSelfPairing d P₁ P₂ true).coevaluation' =
      P₁.coevaluation' ≫ (⟨[d]⟩ : WordCat laws) ◁ (P₂.coevaluation' ▷ (⟨[R.dual d]⟩ : WordCat laws)) := by
  change P₁.coevaluation' ⊗≫ ((⟨[d]⟩ : WordCat laws) ◁ P₂.coevaluation') ▷ (⟨[R.dual d]⟩ : WordCat laws) ⊗≫ 𝟙 _ = _
  have e : P₁.coevaluation' ⊗≫ ((⟨[d]⟩ : WordCat laws) ◁ P₂.coevaluation') ▷ (⟨[R.dual d]⟩ : WordCat laws) ⊗≫ 𝟙 _ =
      P₁.coevaluation' ≫ (⟨[d]⟩ : WordCat laws) ◁ (λ_ (⟨[R.dual d]⟩ : WordCat laws)).inv ≫
        (⟨[d]⟩ : WordCat laws) ◁ (P₂.coevaluation' ▷ (⟨[R.dual d]⟩ : WordCat laws)) ≫
        (⟨[d]⟩ : WordCat laws) ◁ (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ⟨[R.dual d]⟩).hom ≫
        (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩)).inv := by
    monoidal
  rw [e, show (λ_ (⟨[R.dual d]⟩ : WordCat laws)).inv = 𝟙 _ from rfl,
    show (α_ (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ ⟨[R.dual d]⟩).hom = 𝟙 _ from rfl,
    show (α_ (⟨[d]⟩ : WordCat laws) ⟨[R.dual d]⟩ ((⟨[d]⟩ : WordCat laws) ⊗ ⟨[R.dual d]⟩)).inv = 𝟙 _ from rfl,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact congrArg (P₁.coevaluation' ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans (Category.comp_id _)))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
