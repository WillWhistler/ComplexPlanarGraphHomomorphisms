module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Family
public import SymPlGH.Decision.Spaces.Pair.StrandDetectors

/-!
# The passages of detectors through a word and through the word of its realization (Section 15)

See Section 15.

The passage of a detector of a family through a word is intertwined by the realization of the word with its cabled
passage through the realization word (`Realized.relates_rincl`). When a second word has the same realization word and
is realized by a coherence isomorphism, the realization of the first word, read on the second, intertwines the
passages through the two words (`relates_rincl_eqToHom`); as maps of words, the passage of the detector is natural for
it in the passed slot (`aWordDetector_passed_natural`). Naturality in the passed slot passes to the cable of two
detectors (`DetectorPassage.cablePass_passed_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Naturality in the passed slot passes to the cable of two detectors.** -/
theorem cablePass_passed_natural (X Y : DetectorPassage d) {T T' : C} (g : T ⟶ T')
    (hX : (X.obj ◁ g) ≫ X.pass T' = X.pass T ≫ (g ▷ X.obj))
    (hY : (Y.obj ◁ g) ≫ Y.pass T' = Y.pass T ≫ (g ▷ Y.obj)) :
    ((X.obj ⊗ Y.obj) ◁ g) ≫ cablePass X Y T' = cablePass X Y T ≫ (g ▷ (X.obj ⊗ Y.obj)) := by
  unfold cablePass
  rw [MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hY,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.associator_inv_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, hX, MonoidalCategory.comp_whiskerRight_assoc,
    MonoidalCategory.associator_naturality_left, Category.assoc, Category.assoc, Category.assoc, Category.assoc]

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

namespace Realized

variable {D : ChainData d act} {L : Type} (A : Realized D L) {X : C} {q : ∀ b, Passage d X (D.letter b)}

/-- The cabled passages through equal lists are intertwined by the identification of their words. -/
theorem relates_cablePassage_eqToHom {l l' : List Bool} (h : l = l') :
    (D.cablePassage q l).Relates (D.cablePassage q l') (eqToHom (congrArg D.wordObj h)) := by
  subst h
  exact Passage.relates_id _

/-- **The realization of a word, read on a word with the same realization word realized by a coherence
isomorphism, intertwines the passages through the two words** (Section 15). -/
theorem relates_rincl_eqToHom (rule : A.Rule q) (w w' : FreeMonoidalCategory L) (h : A.rword w = A.rword w')
    {p' : aread A.obj w' = D.wordObj (A.rword w')} (hw' : A.rincl w' = eqToHom p')
    (r : D.wordObj (A.rword w) = aread A.obj w') :
    ((A.rLetters rule).word w).Relates ((A.rLetters rule).word w') (A.rincl w ≫ eqToHom r) := by
  have h1 := A.relates_rincl rule w
  have h2 := A.relates_rincl rule w'
  rw [hw'] at h2
  have h3 := Passage.Relates.inv (g := eqToIso p') h2
  have h4 := (h1.comp (relates_cablePassage_eqToHom (q := q) h)).comp h3
  simp only [eqToIso.inv, eqToHom_trans, Category.assoc] at h4
  exact h4

end Realized

/-- **The passage of a detector through words is natural in the passed slot for the realization of a word read on a
word with the same realization word realized by a coherence isomorphism.** -/
theorem aWordDetector_passed_natural {D : ChainData d act} {L : Type} (A : Realized D L) {ℓ : L}
    {q : ∀ b, Passage d (A.obj ℓ) (D.letter b)} (rule : A.Rule q) (w w' : FreeMonoidalCategory L)
    (h : A.rword w = A.rword w') {p' : aread A.obj w' = D.wordObj (A.rword w')} (hw' : A.rincl w' = eqToHom p')
    (r : D.wordObj (A.rword w) = aread A.obj w') :
    ((aWordDetector (w := FreeMonoidalCategory.of ℓ) (A.rLetters rule)).obj ◁
        (InducedCategory.homMk (A.rincl w ≫ eqToHom r) : (show AWords A.obj from w) ⟶ w')) ≫
      (aWordDetector (w := FreeMonoidalCategory.of ℓ) (A.rLetters rule)).pass w' =
    (aWordDetector (w := FreeMonoidalCategory.of ℓ) (A.rLetters rule)).pass w ≫
      ((InducedCategory.homMk (A.rincl w ≫ eqToHom r) : (show AWords A.obj from w) ⟶ w') ▷
        (aWordDetector (w := FreeMonoidalCategory.of ℓ) (A.rLetters rule)).obj) :=
  InducedCategory.hom_ext (A.relates_rincl_eqToHom rule w w' h hw' r)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
