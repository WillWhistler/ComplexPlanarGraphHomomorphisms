module

public import SymPlGH.Evaluation.Symmetric.ExtrasHalfBraiding
public import SymPlGH.Evaluation.Symmetric.PaletteInclusion

/-!
# Every object of the palette with the extras is a retract of an old word

See Lemma 17.16: all objects of the larger category embed in finite sums of words in
`V`. A range with the extras retracts onto the word of its idempotent (`toWordQ₂`,
`fromWordQ₂`), and that word, with the identity projection, is the image of the same word of the
palette (`paletteWordObj`). So every object of the palette with the extras is a retract of the
inclusion of an object of the palette (`palette₂_cover`): the `cover` input of the selection of
the opened palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {d : ComplexDagger C}

/-- An arrow between the carriers of two projections, cut down by both projections. -/
def cutHom (P Q : DaggerKaroubi d) (f : P.obj.X ⟶ Q.obj.X) : P ⟶ Q :=
  ObjectProperty.homMk ⟨P.obj.p ≫ f ≫ Q.obj.p, by
    simp only [← Category.assoc, P.obj.idem]
    simp only [Category.assoc, Q.obj.idem]⟩

/-- **A projection is a retract of any projection with identity carrier projection onto which its
carrier retracts.** -/
theorem retract_of_carrier (P Q : DaggerKaroubi d) (hQ : Q.obj.p = 𝟙 Q.obj.X)
    (t : P.obj.X ⟶ Q.obj.X) (s : Q.obj.X ⟶ P.obj.X) (ts : t ≫ s = 𝟙 P.obj.X) :
    cutHom P Q t ≫ cutHom Q P s = 𝟙 P := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (P.obj.p ≫ t ≫ Q.obj.p) ≫ (Q.obj.p ≫ s ≫ P.obj.p) = P.obj.p
  rw [hQ]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% ts, P.obj.idem]

end Generic

variable (χ : K.ComponentDatum)

/-- The word of a strand word in the palette: the word with the identity projection. -/
def paletteWordObj (W : Word Unit) : UnitPalette χ :=
  ⟨⟨wQ K χ W, 𝟙 _, Category.id_comp _⟩, (K.componentDagger χ).adjoint_id _⟩

/-- **Cover** (Lemma 17.16): every object of the palette with the extras is a
retract of the inclusion of a word of the palette. -/
theorem palette₂_cover (W : UnitPalette₂ χ) :
    ∃ (X : UnitPalette χ) (i : W ⟶ (paletteInclusion χ).obj X) (p : (paletteInclusion χ).obj X ⟶ W),
      i ≫ p = 𝟙 W := by
  let Y : χ.ext.Ambient := CategoryTheory.Quotient.as (C := χ.ext.Opened₂) W.obj.X
  refine ⟨paletteWordObj χ Y.obj.X.word, cutHom _ _ (toWordQ₂ Y), cutHom _ _ (fromWordQ₂ Y),
    retract_of_carrier _ _ ?_ _ _ (toWordQ₂_fromWordQ₂ Y)⟩
  exact (toExtComponent χ).map_id _

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
