module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyWordSymm
public import SymPlGH.Evaluation.Odd.Detectors.BridgeCompress

/-!
# The passage of the word of two detectors through a word (Lemmas 15.16 and 15.17)

Lemma 15.16 (the passage through a word is cabled from the letters), Lemma 15.17.

The passage of the word `a b` of two detectors through a word is the passage of `b`, then of `a`, through the word
(`DetectorFamily.pairLetters_word_map`, by interchange). So these passages form a square with every map of words
with which the passages of the two detectors do (`DetectorFamily.pairLetters_word_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace DetectorFamily

variable {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

/-- **The passage of the word of two detectors through a word is the passage of the second, then of the first.** -/
theorem pairLetters_word_map (a b : F.Ξ) : ∀ U : FreeMonoidalCategory L,
    ((F.pairLetters a b).word U).map = (((F.letters a).word U).tensorLeft ((F.letters b).word U)).map
  | .of _ => rfl
  | .unit => by
    simp only [ALetters.word, Passage.throughUnit, Passage.tensorLeft]
    monoidal
  | .tensor U V => by
    have hU := pairLetters_word_map a b U
    have hV := pairLetters_word_map a b V
    refine Eq.trans ?_ (tensorLeft_cable_map ((F.letters a).word U) ((F.letters a).word V)
      ((F.letters b).word U) ((F.letters b).word V)).symm
    simp only [ALetters.word, Passage.cable, hU, hV]
    rfl

/-- **The passages of the word of two detectors through two words form a square with a map of the words** when
the passages of the two detectors do. -/
theorem pairLetters_word_natural (a b : F.Ξ) (U V : FreeMonoidalCategory L) {g : aread A.obj U ⟶ aread A.obj V}
    (ha : (A.obj (F.letter a) ◁ g) ≫ ((F.letters a).word V).map = ((F.letters a).word U).map ≫ (g ▷ _))
    (hb : (A.obj (F.letter b) ◁ g) ≫ ((F.letters b).word V).map = ((F.letters b).word U).map ≫ (g ▷ _)) :
    ((A.obj (F.letter a) ⊗ A.obj (F.letter b)) ◁ g) ≫ ((F.pairLetters a b).word V).map =
      ((F.pairLetters a b).word U).map ≫ (g ▷ _) := by
  rw [pairLetters_word_map, pairLetters_word_map]
  exact tensorLeftMap_natural ha hb

end DetectorFamily

end SymPlGH.Evaluation.Odd.Detectors.Alpha
