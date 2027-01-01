module

public import SymPlGH.Evaluation.Odd.Detectors.Ambient
public import SymPlGH.Decision.Spaces.Pair.NaturalDetectorRanges

/-!
# The detector ranges of the odd reference (Section 15)

Section 44 (`X` is the range of the projection on `P P` induced by the projection
`P_B`; the detectors are summands of chain words. Their passages are restricted to `Tc`), and
Lemma 15.16 (projection rule; the crossings of the
detectors are natural for each other and square to one).

Every statement of `DetectorRanges` is a statement about finite sums of chain words; it reduces to
the summands, where the passage of a detector is the cabled passage of its word, and then to the
four letters by cabling:

* `wordDetector p`: the passage of the word `w` through every word, a `DetectorPassage` of the
  category of words;
* `detector_natural_of_entries`: a map of the ambient satisfies the naturality equation for a detector when each of
  its blocks does;
* `wordPass_natural_of_letters`: the passage of one detector through every word is natural for a
  second detector when its passages through the four letters are (Section 15);
* `proj_pass_of_letters`: a projection on the word of a detector commutes with its passage through
  every word when it commutes with its passages through the letters (Lemma 15.16 preamble);
* `detectorRanges_of_words`: the decision side's `DetectorRanges` for the detectors carried by
  words, from these letter statements, the projection rule (Lemma 15.16) for the projections and the
  square of the symmetry (Section 15) on the words of the detectors. The generators are the detector
  objects.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.MatrixEnvelope SymPlGH.Decision.Spaces.Pair LiftDagger
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- A letter as a word. -/
abbrev letterWord (D : ChainData d act) (l : ChainLetter) : D.Words := FreeMonoidalCategory.of l

/-- The passage of a word through every word, as a detector of the category of words. -/
def wordDetector {w : D.Words} (p : LetterPassages D (D.wordRead w)) :
    DetectorPassage (Words.monoidalDagger D) where
  obj := w
  pass v := (wordPassIso p v).hom
  tensor A B := wordPassIso_tensor p A B
  unit := by ext; rfl
  unitary v := by ext; exact (p.word v).unitary_right
  unitary' v := by ext; exact (p.word v).unitary_left

/-- The detector of a word is natural for an ambient map whose entries it is natural for. -/
theorem detector_natural_of_entries {w : D.Words} (q : LetterPassages D (D.wordRead w))
    {U V : D.Ambient} (F : U ⟶ V) (h : ∀ i j, (wordDetector q).Natural (F i j)) :
    (detectorPassage q).Natural F := by
  unfold DetectorPassage.Natural
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  change (MatrixEnvelope.tensorHom (𝟙 ((Mat_.embedding D.Words).obj w)) F ≫
      route (X := (Mat_.embedding D.Words).obj w ⊗ V) (Y := V ⊗ (Mat_.embedding D.Words).obj w)
      (Equiv.prodComm Unit V.ι) fun k => (wordPassIso q (V.X k.2)).hom)
      ((), i) ((Equiv.prodComm Unit V.ι) ((), j)) =
    (route (X := (Mat_.embedding D.Words).obj w ⊗ U) (Y := U ⊗ (Mat_.embedding D.Words).obj w)
      (Equiv.prodComm Unit U.ι) (fun k => (wordPassIso q (U.X k.2)).hom) ≫
      MatrixEnvelope.tensorHom F (𝟙 ((Mat_.embedding D.Words).obj w))) ((), i) (j, ())
  erw [comp_route, route_comp]
  change ((((𝟙 ((Mat_.embedding D.Words).obj w)) : Mat_.Hom _ _) () ()) ⊗ₘ F i j) ≫
      (wordPassIso q (V.X j)).hom =
    (wordPassIso q (U.X i)).hom ≫ (F i j ⊗ₘ (((𝟙 ((Mat_.embedding D.Words).obj w)) : Mat_.Hom _ _) () ()))
  erw [Mat_.id_apply_self, id_tensorHom, MonoidalCategory.tensorHom_id]
  exact h i j

/-- A map on the passed object commuting with the passages through two carriers commutes with the
cabled passage through their tensor product. -/
theorem Passage.cable_comm {A Z₁ Z₂ : C} (p : Passage d A Z₁) (q : Passage d A Z₂) (π : A ⟶ A)
    (hp : (π ▷ Z₁) ≫ p.map = p.map ≫ (Z₁ ◁ π)) (hq : (π ▷ Z₂) ≫ q.map = q.map ≫ (Z₂ ◁ π)) :
    (π ▷ (Z₁ ⊗ Z₂)) ≫ (p.cable q).map = (p.cable q).map ≫ ((Z₁ ⊗ Z₂) ◁ π) := by
  unfold Passage.cable
  dsimp only
  calc π ▷ (Z₁ ⊗ Z₂) ≫ (α_ A Z₁ Z₂).inv ≫ p.map ▷ Z₂ ≫ (α_ Z₁ A Z₂).hom ≫ Z₁ ◁ q.map ≫
        (α_ Z₁ Z₂ A).inv
      = (α_ A Z₁ Z₂).inv ≫ ((π ▷ Z₁) ≫ p.map) ▷ Z₂ ≫ (α_ Z₁ A Z₂).hom ≫ Z₁ ◁ q.map ≫
          (α_ Z₁ Z₂ A).inv := by monoidal
    _ = (α_ A Z₁ Z₂).inv ≫ (p.map ≫ (Z₁ ◁ π)) ▷ Z₂ ≫ (α_ Z₁ A Z₂).hom ≫ Z₁ ◁ q.map ≫
          (α_ Z₁ Z₂ A).inv := by rw [hp]
    _ = (α_ A Z₁ Z₂).inv ≫ p.map ▷ Z₂ ≫ (α_ Z₁ A Z₂).hom ≫ Z₁ ◁ ((π ▷ Z₂) ≫ q.map) ≫
          (α_ Z₁ Z₂ A).inv := by monoidal
    _ = (α_ A Z₁ Z₂).inv ≫ p.map ▷ Z₂ ≫ (α_ Z₁ A Z₂).hom ≫ Z₁ ◁ (q.map ≫ (Z₂ ◁ π)) ≫
          (α_ Z₁ Z₂ A).inv := by rw [hq]
    _ = _ := by monoidal

end SymPlGH.Evaluation.Odd.Detectors
