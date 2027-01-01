module

public import SymPlGH.Decision.Spaces.Words.Qmap

/-!
# Passages of symmetric words through symmetric words

Lemma 43.2: the swaps cabled to a passage `passSym W B` of a
symmetric word `W` through a symmetric word `B`. It is a symmetric map
(`passSym_mem`), trivial for the empty word (`passSym_empty`), and the
passage of a product is the cabled product of passages (`passSym_tensorLeft`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}
variable (P : LetterPassages κ Λ R D)

/-- The passage of the symmetric word `W` through the symmetric word `B`,
passing the letters of `B` in order. -/
def passSym (W : Word Λ) : (B : Word Λ) → real D W ⊗ real D B ⟶ real D B ⊗ real D W
  | .empty => (ρ_ _).hom ≫ (λ_ _).inv
  | .letter b => P.passLetter W (.inl b)
  | .tensor B₁ B₂ => (α_ _ _ _).inv ≫ passSym W B₁ ▷ real D B₂ ≫ (α_ _ _ _).hom ≫
      real D B₁ ◁ passSym W B₂ ≫ (α_ _ _ _).inv

variable {P}

/-- When all swaps lie in the symmetric spaces, so does the passage of a symmetric word past a
    symmetric word. -/
theorem passSym_mem {𝒮 : SymmetricSpaces D d}
    (hswap : ∀ a b, P.swap a b ∈ 𝒮.S (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a)))
    (W : Word Λ) : ∀ B : Word Λ, passSym P W B ∈ 𝒮.S (.tensor W B) (.tensor B W)
  | .empty => 𝒮.comp_mem (𝒮.rightUnitor_mem _) (𝒮.leftUnitor_inv_mem _)
  | .letter b => by
    show LetterPassages.cable _ W ∈ _
    induction W with
    | empty => exact 𝒮.comp_mem (𝒮.leftUnitor_mem _) (𝒮.rightUnitor_inv_mem _)
    | letter a => exact hswap a b
    | tensor W₁ W₂ h₁ h₂ =>
      simp only [LetterPassages.cable]
      exact 𝒮.comp_mem (𝒮.assoc_mem _ _ _) (𝒮.comp_mem (𝒮.whiskerLeft_mem _ h₂)
        (𝒮.comp_mem (𝒮.assoc_inv_mem _ _ _) (𝒮.comp_mem (𝒮.whiskerRight_mem h₁ _)
          (𝒮.assoc_mem _ _ _))))
  | .tensor B₁ B₂ => by
    simp only [passSym]
    exact 𝒮.comp_mem (𝒮.assoc_inv_mem _ _ _) (𝒮.comp_mem (𝒮.whiskerRight_mem (passSym_mem hswap W B₁) _)
      (𝒮.comp_mem (𝒮.assoc_mem _ _ _) (𝒮.comp_mem (𝒮.whiskerLeft_mem _ (passSym_mem hswap W B₂))
        (𝒮.assoc_inv_mem _ _ _))))

/-- The passage of the empty symmetric word is the unitors. -/
theorem passSym_empty : ∀ B : Word Λ, passSym P (.empty) B = (λ_ (real D B)).hom ≫ (ρ_ _).inv
  | .empty => by simp only [passSym]; monoidal
  | .letter b => rfl
  | .tensor B₁ B₂ => by
    simp only [passSym, passSym_empty B₁, passSym_empty B₂]
    monoidal

/-- The passage of a tensor symmetric word is the passages of the factors between associators. -/
theorem passSym_tensorLeft (W₁ W₂ : Word Λ) : ∀ B : Word Λ,
    passSym P (.tensor W₁ W₂) B = (α_ _ _ _).hom ≫ real D W₁ ◁ passSym P W₂ B ≫ (α_ _ _ _).inv ≫
      passSym P W₁ B ▷ real D W₂ ≫ (α_ _ _ _).hom
  | .empty => by simp only [passSym]; monoidal
  | .letter b => rfl
  | .tensor B₁ B₂ => by
    have e1 : passSym P (.tensor W₁ W₂) (.tensor B₁ B₂) =
        𝟙 ((real D W₁ ⊗ real D W₂) ⊗ (real D B₁ ⊗ real D B₂)) ⊗≫
          ((real D W₁ ◁ passSym P W₂ B₁) ▷ real D B₂) ⊗≫
            (passSym P W₁ B₁ ▷ (real D W₂ ⊗ real D B₂) ≫ (real D B₁ ⊗ real D W₁) ◁ passSym P W₂ B₂) ⊗≫
              ((real D B₁ ◁ passSym P W₁ B₂) ▷ real D W₂) ⊗≫
                𝟙 ((real D B₁ ⊗ real D B₂) ⊗ (real D W₁ ⊗ real D W₂)) := by
      simp only [passSym, passSym_tensorLeft W₁ W₂ B₁, passSym_tensorLeft W₁ W₂ B₂,
        MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      monoidal
    rw [e1, ← whisker_exchange]
    simp only [passSym]
    monoidal


variable (P) in
/-- The slide of a symmetric word `W` through a map `b : R_m B → R_{m'}`:
`c_{W,m'} (1_W b) = (b 1_W) c_{W, R_m B}` with the cabled passage of `W`
through `R_m` and then `B` (the slide equation of Lemma 43.2). -/
def SlideFor (W : Word Λ) {m m' : κ} {B : Word Λ} (b : gl R D (.inr m) ⊗ real D B ⟶ gl R D (.inr m')) :
    Prop :=
  real D W ◁ b ≫ P.passLetter W (.inr m') =
    (α_ _ _ _).inv ≫ P.passLetter W (.inr m) ▷ real D B ≫ (α_ _ _ _).hom ≫
      gl R D (.inr m) ◁ passSym P W B ≫ (α_ _ _ _).inv ≫ b ▷ real D W

/-- **Slides through `b` extend from letters to words** by cabling. -/
theorem slideFor_word {m m' : κ} {B : Word Λ} {b : gl R D (.inr m) ⊗ real D B ⟶ gl R D (.inr m')}
    (h : ∀ a, SlideFor P (.letter a) b) : ∀ W, SlideFor P W b
  | .empty => by
    simp only [SlideFor, passSym_empty, LetterPassages.passLetter, LetterPassages.cable]
    monoidal
  | .letter a => h a
  | .tensor W₁ W₂ => by
    have ih₁ := slideFor_word h W₁
    have ih₂ := slideFor_word h W₂
    simp only [SlideFor] at ih₁ ih₂ ⊢
    calc real D (.tensor W₁ W₂) ◁ b ≫ P.passLetter (.tensor W₁ W₂) (.inr m')
        = 𝟙 ((real D W₁ ⊗ real D W₂) ⊗ (gl R D (.inr m) ⊗ real D B)) ⊗≫
            real D W₁ ◁ (real D W₂ ◁ b ≫ P.passLetter W₂ (.inr m')) ⊗≫
              (P.passLetter W₁ (.inr m') ▷ real D W₂) ⊗≫
                𝟙 (gl R D (.inr m') ⊗ (real D W₁ ⊗ real D W₂)) := by
          simp only [LetterPassages.passLetter, LetterPassages.cable]
          monoidal
      _ = 𝟙 ((real D W₁ ⊗ real D W₂) ⊗ (gl R D (.inr m) ⊗ real D B)) ⊗≫
            (real D W₁ ◁ (P.passLetter W₂ (.inr m) ▷ real D B)) ⊗≫
              (real D W₁ ◁ (gl R D (.inr m) ◁ passSym P W₂ B)) ⊗≫
                ((real D W₁ ◁ b ≫ P.passLetter W₁ (.inr m')) ▷ real D W₂) ⊗≫
                  𝟙 (gl R D (.inr m') ⊗ (real D W₁ ⊗ real D W₂)) := by
          rw [ih₂]
          monoidal
      _ = 𝟙 ((real D W₁ ⊗ real D W₂) ⊗ (gl R D (.inr m) ⊗ real D B)) ⊗≫
            (real D W₁ ◁ (P.passLetter W₂ (.inr m) ▷ real D B)) ⊗≫
              ((real D W₁ ⊗ gl R D (.inr m)) ◁ passSym P W₂ B ≫
                P.passLetter W₁ (.inr m) ▷ (real D B ⊗ real D W₂)) ⊗≫
                (gl R D (.inr m) ◁ (passSym P W₁ B ▷ real D W₂)) ⊗≫
                  (b ▷ (real D W₁ ⊗ real D W₂)) ⊗≫
                    𝟙 (gl R D (.inr m') ⊗ (real D W₁ ⊗ real D W₂)) := by
          rw [ih₁]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          simp only [passSym_tensorLeft, LetterPassages.passLetter, LetterPassages.cable]
          monoidal

end SymPlGH.Decision.Spaces.Words
