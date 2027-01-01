module

public import SymPlGH.Evaluation.Odd.Chains.BimTwisted
public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords
public import SymPlGH.Evaluation.Odd.Chains.InlWords

/-!
# Twisted unitaries of the words in the wire and the cables of passages through them (Lemma 13.27)

Lemma 13.27, Lemma 15.16 (the words in `W` and `Wᵛ`).

For a chain datum in the words in letters read as bimodules over the reference:

* `BimCat.wordTwist`: from twisted unitaries of the readings of `W` and `Wᵛ`, the twisted unitary of the reading of
  every word, the balanced product of those of its letters;
* `BimCat.cablePassage_twist`: **the cables of passages through the letters intertwined by twisted unitaries are
  intertwined by the twisted unitaries of the words** (by induction on the word, each step a map of twisted
  correspondences);
* `Shores.shoreToWords_chainPassage_hom`, `shoreToWords_matePassage_hom`: the chain and mate passages of a shore read
  in the words have the chain and mate passages of the shore as underlying maps;
* `passageInl_letters_hom`: a passage between letters read with more letters has the same underlying map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords
open SymPlGH.Decision.Spaces (Word)

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A passage between letters read with more letters has the same underlying map.** -/
theorem passageInl_letters_hom {L Ξ : Type} {B : L → C} {B' : Ξ → C} {x w : L}
    (P : Passage (dagger B d) (Word.letter x) (Word.letter w)) :
    (passageInl (B' := B') P).map.hom = P.map.hom := by
  change (realIso B B' (Word.tensor (Word.letter x) (Word.letter w))).hom ≫ P.map.hom ≫
      (realIso B B' (Word.tensor (Word.letter w) (Word.letter x))).inv = P.map.hom
  rw [realIso_tensor_hom, realIso_tensor_inv]
  change ((Iso.refl _).hom ⊗ₘ (Iso.refl _).hom) ≫ P.map.hom ≫ ((Iso.refl _).inv ⊗ₘ (Iso.refl _).inv) = P.map.hom
  simp only [Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  exact Category.comp_id _

end Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

variable {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (dagger read₁ (bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (dagger read₂ (bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (dagger read₁ (bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainData (dagger read₂ (bimMonoidalDagger (F := F))) act₂)
  (uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b))
    (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b)))

/-- **The twisted unitary of a word in `W` and `Wᵛ`**: the balanced product of those of its letters. -/
def wordTwist (T : List Bool) : TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T))
    (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T)) :=
  List.rec (motive := fun T => TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T))
      (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T)))
    (TwistIso.unit F a) (fun b _ ih => (uL b).tensor ih) T

/-- The words in `W` and `Wᵛ` of the two chain data with the twisted unitary between them. -/
abbrev twWord (T : List Bool) : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T), SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T),
    wordTwist D₁ D₂ uL T⟩

/-- The letters `W`, `Wᵛ` of the two chain data with the twisted unitary between them. -/
abbrev twLetter (b : Bool) : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b), SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b),
    uL b⟩

variable {X₁ : Words read₁} {X₂ : Words read₂}
  (p₁ : ∀ b, Passage (dagger read₁ (bimMonoidalDagger (F := F))) X₁ (D₁.letter b))
  (p₂ : ∀ b, Passage (dagger read₂ (bimMonoidalDagger (F := F))) X₂ (D₂.letter b))
  (uX : TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ X₁) (SymPlGH.Decision.Spaces.Words.real read₂ X₂))
  (hp : ∀ b, ((uL b).tensor uX).U * mat (p₁ b).map.hom = mat (p₂ b).map.hom * (uX.tensor (uL b)).U)

/-- The passing object with the twisted unitary. -/
abbrev twObj : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read₁ X₁, SymPlGH.Decision.Spaces.Words.real read₂ X₂, uX⟩

/-- The passages through the letters as maps of twisted correspondences. -/
abbrev twLetterPass (b : Bool) : twObj uX ⊗ twLetter D₁ D₂ uL b ⟶ twLetter D₁ D₂ uL b ⊗ twObj uX :=
  ⟨(p₁ b).map.hom, (p₂ b).map.hom, hp b⟩

include hp in
/-- **The cables of passages intertwined by twisted unitaries are intertwined by the twisted unitaries of the
words.** -/
theorem cablePassage_twist (T : List Bool) :
    ((wordTwist D₁ D₂ uL T).tensor uX).U * mat (D₁.cablePassage p₁ T).map.hom =
      mat (D₂.cablePassage p₂ T).map.hom * (uX.tensor (wordTwist D₁ D₂ uL T)).U := by
  induction T with
  | nil => exact ((ρ_ (twObj uX)).hom ≫ (λ_ (twObj uX)).inv).comm
  | cons b T ih =>
    exact ((α_ (twObj uX) (twLetter D₁ D₂ uL b) (twWord D₁ D₂ uL T)).inv ≫
      (twLetterPass D₁ D₂ uL p₁ p₂ uX hp b ▷ twWord D₁ D₂ uL T) ≫
      (α_ (twLetter D₁ D₂ uL b) (twObj uX) (twWord D₁ D₂ uL T)).hom ≫
      (twLetter D₁ D₂ uL b ◁
        (⟨(D₁.cablePassage p₁ T).map.hom, (D₂.cablePassage p₂ T).map.hom, ih⟩ :
          twObj uX ⊗ twWord D₁ D₂ uL T ⟶ twWord D₁ D₂ uL T ⊗ twObj uX)) ≫
      (α_ (twLetter D₁ D₂ uL b) (twWord D₁ D₂ uL T) (twObj uX)).inv).comm

end BimCat

end SymPlGH.Evaluation.Odd.Chains
