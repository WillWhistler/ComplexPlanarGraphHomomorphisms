module

public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# Reduction against a sorted suffix (Theorem 44.4, Step 1; Lemma 43.6(c))

A word `A ++ B` whose suffix `B` is strictly increasing embeds isometrically into a word of central
letters followed by a strictly increasing word, with at most `|A|` central letters
(`exists_reductionAppend`): only the letters of `A` are inserted, each emitting at most one central
letter. At a comparison of two remainders, `A` is the first remainder and `B` the second, so the
central letters of the comparison are at most the number of generating wires.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {Ltr : Type} [LinearOrder Ltr] {Pc Zc : Ltr → C}

/-- **Reduction against a strictly increasing suffix**: for every word `A` and every strictly
increasing word `B`, the word `A ++ B` embeds isometrically into a word of at most `|A|` central
letters followed by a strictly increasing word. -/
theorem exists_reductionAppend (hD : PairData d Pc Zc) : ∀ (A B : List Ltr), B.Pairwise (· < ·) →
    ∃ (zs S : List Ltr) (f : listObj Pc (A ++ B) ⟶ listObj Zc zs ⊗ listObj Pc S),
      IsIsometry d f ∧ S.Pairwise (· < ·) ∧ zs.length ≤ A.length
  | [], B, hB => ⟨[], B, (λ_ _).inv, (LetterPassages.isUnitary_leftUnitor_inv _).1, hB, le_rfl⟩
  | p :: A, B, hB => by
    obtain ⟨zs, S, f, hf, hS, hl⟩ := exists_reductionAppend hD A B hB
    obtain ⟨m, hm⟩ := exists_moveP hD p zs
    obtain ⟨zs', S', g, hg, hS', -, hl'⟩ := exists_insertL hD p S hS
    obtain ⟨k, hk⟩ := exists_joinZ (Zc := Zc) (d := d) zs zs' (listObj Pc S')
    refine ⟨zs ++ zs', S', Pc p ◁ f ≫ (α_ _ _ _).inv ≫ m ▷ _ ≫ (α_ _ _ _).hom ≫
      listObj Zc zs ◁ g ≫ k, ?_, hS', by simp only [List.length_append, List.length_cons]; omega⟩
    exact IsIsometry.comp (hf.whiskerLeft _) (IsIsometry.comp
      (LetterPassages.isUnitary_assoc_inv _ _ _).1
      (IsIsometry.comp (hm.whiskerRight _) (IsIsometry.comp
        (LetterPassages.isUnitary_assoc_hom _ _ _).1
        (IsIsometry.comp (hg.whiskerLeft _) hk))))

end SymPlGH.Decision.Spaces.Words
