module

public import SymPlGH.Decision.Spaces.Words.Prefix

/-!
# Passing a remainder letter through symmetric maps

See Lemma 43.2: for a symmetric map
`f : U → W` consider `c_{W,l} (f 1_l) c_{U,l}^*` (`qmap`). It is functorial
(`qmap_id`, `qmap_comp`), commutes with adjoints (`qmap_adjoint`), sends the
coherence maps to their whiskerings (`qmap_assoc`, `qmap_leftUnitor`,
`qmap_rightUnitor`, since the cabled passages are coherent), and on
`f 1_{U₂}` the passage of the suffix cancels (`qmap_whiskerRight`).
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

/-- `c_{W,l} (f 1_l) c_{U,l}^*` for a symmetric map `f : U → W`. -/
def qmap (l : κ) {U W : Word Λ} (f : real D U ⟶ real D W) :
    gl R D (.inr l) ⊗ real D U ⟶ gl R D (.inr l) ⊗ real D W :=
  d.adjoint (P.passLetter U (.inr l)) ≫ f ▷ gl R D (.inr l) ≫ P.passLetter W (.inr l)

variable {P}

/-- For unitary passages, the query map of an identity is the identity. -/
theorem qmap_id (hP : P.Unitary d) (l : κ) (U : Word Λ) :
    qmap (d := d) P l (𝟙 (real D U)) = 𝟙 _ := by
  simp only [qmap, MonoidalCategory.id_whiskerRight, Category.id_comp]
  exact (LetterPassages.passLetter_unitary hP U (.inr l)).2

/-- For unitary passages, the query map preserves composition. -/
theorem qmap_comp (hP : P.Unitary d) (l : κ) {U V W : Word Λ} (f : real D U ⟶ real D V)
    (g : real D V ⟶ real D W) :
    qmap (d := d) P l (f ≫ g) = qmap (d := d) P l f ≫ qmap (d := d) P l g := by
  have h := (LetterPassages.passLetter_unitary hP V (.inr l)).1
  simp only [qmap, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h]

/-- The query map commutes with adjoints. -/
theorem qmap_adjoint (l : κ) {U W : Word Λ} (f : real D U ⟶ real D W) :
    d.adjoint (qmap (d := d) P l f) = qmap (d := d) P l (d.adjoint f) := by
  simp only [qmap, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc]

/-- The cabled passage through a rebracketed word is conjugated by associators. -/
theorem cable_assoc (l : κ) (U₁ U₂ U₃ : Word Λ) :
    P.passLetter (.tensor (.tensor U₁ U₂) U₃) (.inr l) =
      (α_ _ _ _).hom ▷ gl R D (.inr l) ≫ P.passLetter (.tensor U₁ (.tensor U₂ U₃)) (.inr l) ≫
        gl R D (.inr l) ◁ (α_ _ _ _).inv := by
  simp only [LetterPassages.passLetter, LetterPassages.cable]
  monoidal

/-- The cabled passage through the empty word tensored on the left is conjugated by left unitors. -/
theorem cable_leftUnitor (l : κ) (U : Word Λ) :
    P.passLetter (.tensor .empty U) (.inr l) =
      (λ_ _).hom ▷ gl R D (.inr l) ≫ P.passLetter U (.inr l) ≫ gl R D (.inr l) ◁ (λ_ _).inv := by
  simp only [LetterPassages.passLetter, LetterPassages.cable]
  monoidal

/-- The cabled passage through the empty word tensored on the right is conjugated by right unitors. -/
theorem cable_rightUnitor (l : κ) (U : Word Λ) :
    P.passLetter (.tensor U .empty) (.inr l) =
      (ρ_ _).hom ▷ gl R D (.inr l) ≫ P.passLetter U (.inr l) ≫ gl R D (.inr l) ◁ (ρ_ _).inv := by
  simp only [LetterPassages.passLetter, LetterPassages.cable]
  monoidal

/-- A coherence-type identity `c_X = u ▷ l ≫ c_Y ≫ l ◁ u⁻¹` gives `qmap u = 1_l u`. -/
theorem qmap_of_cable (hP : P.Unitary d) (l : κ) {X Y : Word Λ} (u : real D X ≅ real D Y)
    (hu : d.adjoint u.hom = u.inv)
    (h : P.passLetter X (.inr l) =
      u.hom ▷ gl R D (.inr l) ≫ P.passLetter Y (.inr l) ≫ gl R D (.inr l) ◁ u.inv) :
    qmap (d := d) P l u.hom = gl R D (.inr l) ◁ u.hom := by
  have hY := (LetterPassages.passLetter_unitary hP Y (.inr l)).2
  have hu' : d.adjoint u.inv = u.hom := by rw [← hu, d.adjoint_adjoint]
  simp only [qmap, h, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, hu, hu',
    Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, hY, Category.comp_id]

/-- For unitary passages, the query map sends associators to associators. -/
theorem qmap_assoc (hP : P.Unitary d) (l : κ) (U₁ U₂ U₃ : Word Λ) :
    qmap (d := d) P l (U := .tensor (.tensor U₁ U₂) U₃) (W := .tensor U₁ (.tensor U₂ U₃))
      (α_ (real D U₁) (real D U₂) (real D U₃)).hom =
      gl R D (.inr l) ◁ (α_ (real D U₁) (real D U₂) (real D U₃)).hom :=
  qmap_of_cable hP l (X := .tensor (.tensor U₁ U₂) U₃) (Y := .tensor U₁ (.tensor U₂ U₃))
    (α_ _ _ _) (d.adjoint_associator _ _ _) (cable_assoc l U₁ U₂ U₃)

/-- For unitary passages, the query map sends left unitors to left unitors. -/
theorem qmap_leftUnitor (hP : P.Unitary d) (l : κ) (U : Word Λ) :
    qmap (d := d) P l (U := .tensor .empty U) (W := U) (λ_ (real D U)).hom =
      gl R D (.inr l) ◁ (λ_ (real D U)).hom :=
  qmap_of_cable hP l (X := .tensor .empty U) (Y := U) (λ_ _) (d.adjoint_leftUnitor _)
    (cable_leftUnitor l U)

/-- For unitary passages, the query map sends right unitors to right unitors. -/
theorem qmap_rightUnitor (hP : P.Unitary d) (l : κ) (U : Word Λ) :
    qmap (d := d) P l (U := .tensor U .empty) (W := U) (ρ_ (real D U)).hom =
      gl R D (.inr l) ◁ (ρ_ (real D U)).hom :=
  qmap_of_cable hP l (X := .tensor U .empty) (Y := U) (ρ_ _) (d.adjoint_rightUnitor _)
    (cable_rightUnitor l U)

/-- **A symmetric suffix passes first and cancels.** -/
theorem qmap_whiskerRight (hP : P.Unitary d) (l : κ) {U₁ V₁ : Word Λ} (f : real D U₁ ⟶ real D V₁)
    (U₂ : Word Λ) :
    qmap (d := d) P l (U := .tensor U₁ U₂) (W := .tensor V₁ U₂) (f ▷ real D U₂) =
      (α_ _ _ _).inv ≫ qmap (d := d) P l f ▷ real D U₂ ≫ (α_ _ _ _).hom := by
  have h2 := (LetterPassages.passLetter_unitary hP U₂ (.inr l)).2
  have e1 : qmap (d := d) P l (U := .tensor U₁ U₂) (W := .tensor V₁ U₂) (f ▷ real D U₂) =
      𝟙 (gl R D (.inr l) ⊗ (real D U₁ ⊗ real D U₂)) ⊗≫
        (d.adjoint (P.passLetter U₁ (.inr l)) ▷ real D U₂) ⊗≫
          (real D U₁ ◁ d.adjoint (P.passLetter U₂ (.inr l)) ≫ f ▷ (real D U₂ ⊗ gl R D (.inr l)) ≫
            real D V₁ ◁ P.passLetter U₂ (.inr l)) ⊗≫
          (P.passLetter V₁ (.inr l) ▷ real D U₂) ⊗≫ 𝟙 (gl R D (.inr l) ⊗ (real D V₁ ⊗ real D U₂)) := by
    simp only [qmap, LetterPassages.passLetter, LetterPassages.cable, d.adjoint_comp,
      d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, adjoint_associator_inv',
      MonoidalCategory.comp_whiskerRight, Category.assoc]
    monoidal
  rw [e1, exch3, h2, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [qmap, MonoidalCategory.comp_whiskerRight, Category.assoc]
  monoidal

end SymPlGH.Decision.Spaces.Words
