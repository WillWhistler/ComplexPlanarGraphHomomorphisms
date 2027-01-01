module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPackedPendants

/-!
# Padding a projected word with neutral attachments

The private part of a padded word has a constant vertex and edge
bound. The source marks that encode the word remain individually
placed, and the blank slots contribute only to the scalar.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarHom SymPlGH.TwoSorted.ProductPendant
open scoped BigOperators Classical

noncomputable section

variable {q m n width : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

def TwoPrimaryPackedWord.paddedWord {A : Type} (width : ℕ) (word : List A) : List (Option A) :=
  word.map some ++ List.replicate (width-word.length) none
open TwoPrimaryPackedWord

theorem paddedWord_length {A : Type} (word : List A) (fits : word.length ≤ width) :
    (paddedWord width word).length = width := by
  simp only [paddedWord,List.length_append,List.length_map,List.length_replicate,
    Nat.add_sub_of_le fits]

def TwoPrimaryPackedWord.wordSlots {A : Type} (word : List A) (fits : word.length ≤ width) :
    Fin width → Option A :=
  fun i => (paddedWord width word).get (Fin.cast (paddedWord_length word fits).symm i)

private theorem wordSlots_list {A : Type} (word : List A) (fits : word.length ≤ width) :
    List.ofFn (wordSlots word fits) = paddedWord width word := by
  apply List.ext_get (by rw [List.length_ofFn,paddedWord_length word fits])
  intro i a b
  simp only [List.get_ofFn,wordSlots]
  rfl

private theorem wordSlots_grade (side : Bool) (word : List (ShoreMark P side))
    (fits : word.length ≤ width) :
    (∑ i, slotGrade (R := R) side (wordSlots word fits i)) = EffectiveProduct.markGrade R side word := by
  rw [← List.sum_ofFn]
  change (List.ofFn (slotGrade (R := R) side ∘ wordSlots word fits)).sum = _
  rw [← List.map_ofFn,wordSlots_list]
  simp [paddedWord,slotGrade,EffectiveProduct.markGrade,Function.comp_def]

/-- Every real slot is an independent source placement, and the
remaining slots are legal empty-field diagrams. -/
def packedWord (side : Bool) (word : List (ShoreMark P side)) (fits : word.length ≤ width) :
    MarkedRootedMacro R side width (width*2) :=
  D.packedMacro side (wordSlots word fits)

/-- If the word's mark grade is the degree modulo the projected order, the packed word is legal at
    the period power times the degree. -/
theorem packedWord_legalAt (side : Bool) (word : List (ShoreMark P side))
    (fits : word.length ≤ width) (degree : ℕ)
    (legal : EffectiveProduct.markGrade R side word ≡ degree [MOD D.projectedOrder side]) :
    (D.packedWord side word fits).LegalAt (D.period.power * degree) :=
  D.packedMacro_legalAt side (wordSlots word fits) degree (by
    rw [wordSlots_grade]
    exact legal)

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
