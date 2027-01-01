module

public import SymPlGH.Decision.Spaces.Words.Closure

/-!
# Passages of symmetric words through letters and words

Lemma 43.2, second item of the data: unitary passages
`c_{D,i} : D R_i → R_i D` for each symmetric letter, and the swaps on
symmetric pairs, cabled to `c_{U,X} : U X → X U` by passing adjacent letters
in order. The general letters are the symmetric letters and the remainders
(`Λ ⊕ κ`), read by `Sum.elim D R`. `passLetter U L` passes the symmetric word
`U` through one general letter, `pass U X` through a general word `X`, and
`passRem U i` through the remainder `R_i` (the unit for `R₀`). All are
unitary when the supplied swaps and letter passages are (`pass_unitary`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

/-- A map with its adjoint as two-sided inverse. -/
def IsUnitary (d : MonoidalDagger C) {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≫ d.adjoint f = 𝟙 X ∧ d.adjoint f ≫ f = 𝟙 Y

/-- The reading of a general letter. -/
@[reducible] def gl (R : κ → C) (D : Λ → C) : Λ ⊕ κ → C
  | .inl a => D a
  | .inr l => R l

/-- The supplied passages of Lemma 43.2: swaps of symmetric letters and the
passages `c_{D,l} : D R_l → R_l D`. -/
structure LetterPassages (κ Λ : Type) (R : κ → C) (D : Λ → C) where
  swap : ∀ a b : Λ, D a ⊗ D b ⟶ D b ⊗ D a
  remPass : ∀ (a : Λ) (l : κ), D a ⊗ R l ⟶ R l ⊗ D a

namespace LetterPassages

variable (P : LetterPassages κ Λ R D)

/-- The passage of a symmetric letter through a general letter. -/
def letter (a : Λ) : (L : Λ ⊕ κ) → D a ⊗ gl R D L ⟶ gl R D L ⊗ D a
  | .inl b => P.swap a b
  | .inr l => P.remPass a l

/-- The cabled passage of a symmetric word through an object, from passages
of its letters. -/
def cable {X : C} (c : ∀ a : Λ, D a ⊗ X ⟶ X ⊗ D a) : (U : Word Λ) → real D U ⊗ X ⟶ X ⊗ real D U
  | .empty => (λ_ X).hom ≫ (ρ_ X).inv
  | .letter a => c a
  | .tensor U₁ U₂ => (α_ _ _ _).hom ≫ real D U₁ ◁ cable c U₂ ≫ (α_ _ _ _).inv ≫
      cable c U₁ ▷ real D U₂ ≫ (α_ _ _ _).hom

/-- The passage `c_{U,L}` of a symmetric word through a general letter. -/
def passLetter (U : Word Λ) (L : Λ ⊕ κ) : real D U ⊗ gl R D L ⟶ gl R D L ⊗ real D U :=
  cable (fun a => P.letter a L) U

/-- The passage `c_{U,X}` of a symmetric word through a general word,
passing the letters of `X` in order. -/
def pass (U : Word Λ) : (X : Word (Λ ⊕ κ)) → real D U ⊗ real (gl R D) X ⟶ real (gl R D) X ⊗ real D U
  | .empty => (ρ_ _).hom ≫ (λ_ _).inv
  | .letter L => P.passLetter U L
  | .tensor X₁ X₂ => (α_ _ _ _).inv ≫ pass U X₁ ▷ real (gl R D) X₂ ≫ (α_ _ _ _).hom ≫
      real (gl R D) X₁ ◁ pass U X₂ ≫ (α_ _ _ _).inv

/-- The supplied swaps and passages are unitary. -/
def Unitary (d : MonoidalDagger C) : Prop :=
  (∀ a b, IsUnitary d (P.swap a b)) ∧ ∀ a l, IsUnitary d (P.remPass a l)

variable {P}

/-- The adjoint of the associator is the inverse associator. -/
theorem adjoint_associator_hom (X Y Z : C) : d.adjoint (α_ X Y Z).hom = (α_ X Y Z).inv :=
  d.adjoint_associator X Y Z

/-- Unitaries are closed under composition. -/
theorem isUnitary_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnitary d f)
    (hg : IsUnitary d g) : IsUnitary d (f ≫ g) := by
  refine ⟨?_, ?_⟩
  · rw [d.adjoint_comp, Category.assoc, ← Category.assoc g, hg.1, Category.id_comp, hf.1]
  · rw [d.adjoint_comp, Category.assoc, ← Category.assoc (d.adjoint f), hf.2, Category.id_comp,
      hg.2]

/-- An isomorphism whose adjoint is its inverse is unitary. -/
theorem isUnitary_iso_hom {X Y : C} (e : X ≅ Y) (he : d.adjoint e.hom = e.inv) :
    IsUnitary d e.hom := by
  rw [IsUnitary, he]; exact ⟨e.hom_inv_id, e.inv_hom_id⟩

/-- The inverse of an isomorphism whose adjoint inverse is the forward map is unitary. -/
theorem isUnitary_iso_inv {X Y : C} (e : X ≅ Y) (he : d.adjoint e.inv = e.hom) :
    IsUnitary d e.inv := by
  rw [IsUnitary, he]; exact ⟨e.inv_hom_id, e.hom_inv_id⟩

/-- Unitaries are closed under left whiskering. -/
theorem isUnitary_whiskerLeft (X : C) {Y Z : C} {f : Y ⟶ Z} (hf : IsUnitary d f) :
    IsUnitary d (X ◁ f) := by
  rw [IsUnitary, d.adjoint_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, hf.1, hf.2]
  exact ⟨MonoidalCategory.whiskerLeft_id _ _, MonoidalCategory.whiskerLeft_id _ _⟩

/-- Unitaries are closed under right whiskering. -/
theorem isUnitary_whiskerRight {X Y : C} {f : X ⟶ Y} (hf : IsUnitary d f) (Z : C) :
    IsUnitary d (f ▷ Z) := by
  rw [IsUnitary, d.adjoint_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.comp_whiskerRight, hf.1, hf.2]
  exact ⟨MonoidalCategory.id_whiskerRight _ _, MonoidalCategory.id_whiskerRight _ _⟩

/-- Associators are unitary. -/
theorem isUnitary_assoc_hom (X Y Z : C) : IsUnitary d (α_ X Y Z).hom :=
  isUnitary_iso_hom _ (d.adjoint_associator X Y Z)

/-- Inverse associators are unitary. -/
theorem isUnitary_assoc_inv (X Y Z : C) : IsUnitary d (α_ X Y Z).inv :=
  isUnitary_iso_inv _ (adjoint_associator_inv' X Y Z)

/-- Left unitors are unitary. -/
theorem isUnitary_leftUnitor_hom (X : C) : IsUnitary d (λ_ X).hom :=
  isUnitary_iso_hom _ (d.adjoint_leftUnitor X)

/-- Inverse left unitors are unitary. -/
theorem isUnitary_leftUnitor_inv (X : C) : IsUnitary d (λ_ X).inv :=
  isUnitary_iso_inv _ (by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint])

/-- Right unitors are unitary. -/
theorem isUnitary_rightUnitor_hom (X : C) : IsUnitary d (ρ_ X).hom :=
  isUnitary_iso_hom _ (d.adjoint_rightUnitor X)

/-- Inverse right unitors are unitary. -/
theorem isUnitary_rightUnitor_inv (X : C) : IsUnitary d (ρ_ X).inv :=
  isUnitary_iso_inv _ (by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint])

/-- If every letter crossing is unitary, so is the cabled crossing of every word. -/
theorem cable_unitary {X : C} {c : ∀ a : Λ, D a ⊗ X ⟶ X ⊗ D a} (hc : ∀ a, IsUnitary d (c a)) :
    ∀ U : Word Λ, IsUnitary d (cable c U)
  | .empty => isUnitary_comp (isUnitary_leftUnitor_hom _) (isUnitary_rightUnitor_inv _)
  | .letter a => hc a
  | .tensor U₁ U₂ => by
    simp only [cable]
    exact isUnitary_comp (isUnitary_assoc_hom _ _ _)
      (isUnitary_comp (isUnitary_whiskerLeft _ (cable_unitary hc U₂))
        (isUnitary_comp (isUnitary_assoc_inv _ _ _)
          (isUnitary_comp (isUnitary_whiskerRight (cable_unitary hc U₁) _)
            (isUnitary_assoc_hom _ _ _))))

/-- Every letter passage is unitary when the passages are. -/
theorem letter_unitary (hP : P.Unitary d) (a : Λ) : ∀ L, IsUnitary d (P.letter a L)
  | .inl b => hP.1 a b
  | .inr l => hP.2 a l

/-- For unitary passages, the passage of a symmetric word past a letter is unitary. -/
theorem passLetter_unitary (hP : P.Unitary d) (U : Word Λ) (L : Λ ⊕ κ) :
    IsUnitary d (P.passLetter U L) :=
  cable_unitary (fun a => letter_unitary hP a L) U

/-- For unitary passages, the passage of a symmetric word past every general word is unitary. -/
theorem pass_unitary (hP : P.Unitary d) (U : Word Λ) : ∀ X, IsUnitary d (P.pass U X)
  | .empty => isUnitary_comp (isUnitary_rightUnitor_hom _) (isUnitary_leftUnitor_inv _)
  | .letter L => passLetter_unitary hP U L
  | .tensor X₁ X₂ => by
    simp only [pass]
    exact isUnitary_comp (isUnitary_assoc_inv _ _ _)
      (isUnitary_comp (isUnitary_whiskerRight (pass_unitary hP U X₁) _)
        (isUnitary_comp (isUnitary_assoc_hom _ _ _)
          (isUnitary_comp (isUnitary_whiskerLeft _ (pass_unitary hP U X₂))
            (isUnitary_assoc_inv _ _ _))))

end LetterPassages

end SymPlGH.Decision.Spaces.Words
