module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyWordSymm

/-!
# The double passage of two two-letter words of a detector family (Section 15)

Lemma 15.16 (the double passages of the lifts are trivial, hence those of their words),
Lemma 15.17 (the mutual symmetries of the bundles).

For detectors `a`, `b`, `a'`, `b'` of a family whose letters have trivial double passages, the passage of the word
`a b` through the word `a' b'` followed by the passage of `a' b'` through `a b` is the identity
(`DetectorFamily.pairWord_symm₂`): both cabled passages are interchanges of passages of letters, and the double
passages cancel factor by factor.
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

/-- **(Section 15) on two words of two detectors**: the passage of the word `a b` through the word `a' b'`, followed by
the passage of `a' b'` through `a b`, is trivial when the double passages of the letters of the family are. -/
theorem pairWord_symm₂
    (cross : ∀ x y, (F.letters x (F.letter y)).map ≫ (F.letters y (F.letter x)).map = 𝟙 _) (a b a' b' : F.Ξ) :
    (aWordPassIso (F.pairLetters a b) (FreeMonoidalCategory.of (F.letter a') ⊗
        FreeMonoidalCategory.of (F.letter b'))).hom ≫
      (aWordPassIso (F.pairLetters a' b') (FreeMonoidalCategory.of (F.letter a) ⊗
        FreeMonoidalCategory.of (F.letter b))).hom = 𝟙 _ := by
  ext
  exact (congrArg (_ ≫ ·) (tensorLeft_cable_map (F.letters a' (F.letter a)) (F.letters a' (F.letter b))
    (F.letters b' (F.letter a)) (F.letters b' (F.letter b))).symm).trans
    (cable_tensorLeft_inv (tensorLeft_cable_inv (cross a a') (cross b a'))
      (tensorLeft_cable_inv (cross a b') (cross b b')))

end DetectorFamily

end SymPlGH.Evaluation.Odd.Detectors.Alpha
