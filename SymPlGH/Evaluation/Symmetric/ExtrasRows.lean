module

public import SymPlGH.Evaluation.Symmetric.ExtrasHalfBraiding
public import SymPlGH.Evaluation.Symmetric.UnitStateRows
public import SymPlGH.Evaluation.Symmetric.CodeBalanced
public import SymPlGH.Literature.CompactOpeningDaggerDuality
public import SymPlGH.Decision.Spaces.Fibres.Ranges

/-!
# Row states of the palette with the extras

See Lemma 13.33 (the source rows of the opening) at the larger category of Lemma 17.16. The
component with the extras is not right rigid, so its
row states are built object by object from a faithful positive state `τ` on its closed arrows: a
strand word, read with the extras, has the transported duality of the unit component
(`transportedExactPairing`), and the closure against it, read by `τ`, is a faithful positive row
state (`rowOfPairing`); every object is the range of an isometry into the word of its idempotent
(`toWordQ₂`), and row states pass to such ranges (`rowOfIsometry`). The ranges of projections then
inherit the row states (`palette₂Rows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.ComplexDagger

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The snake recovers an arrow from its bend by an exact pairing. -/
theorem eq_of_bend_pairing (X Y : C) [ExactPairing X Y] {Z : C} (f : X ⟶ Z) :
    f = (λ_ X).inv ≫ ((η_ X Y ≫ (f ▷ Y)) ▷ X) ≫ (α_ Z Y X).hom ≫ (Z ◁ ε_ X Y) ≫ (ρ_ Z).hom := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- **The row state of an object with an exact pairing**: the state of the closure
`η ≫ (a ▷ Y) ≫ η†`. -/
def rowOfPairing (τ : UnitState d) (X Y : C) [ExactPairing X Y] : d.toComplexDagger.RowState X where
  functional := τ.toLinear.comp (show (X ⟶ X) →ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) from
    { toFun := fun a => η_ X Y ≫ (a ▷ Y) ≫ d.adjoint (η_ X Y)
      map_add' := fun a b => by
        simp only [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c a => by
        simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
        rfl })
  hermitian a := by
    change τ.toLinear (η_ X Y ≫ (d.adjoint a ▷ Y) ≫ d.adjoint (η_ X Y)) =
      star (τ.toLinear (η_ X Y ≫ (a ▷ Y) ≫ d.adjoint (η_ X Y)))
    rw [← τ.hermitian, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, d.adjoint_whiskerRight,
      Category.assoc]
  positive Z f := by
    have h : η_ X Y ≫ ((f ≫ d.adjoint f) ▷ Y) ≫ d.adjoint (η_ X Y) =
        (η_ X Y ≫ (f ▷ Y)) ≫ d.adjoint (η_ X Y ≫ (f ▷ Y)) := by
      rw [d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
    change 0 ≤ (τ.toLinear (η_ X Y ≫ ((f ≫ d.adjoint f) ▷ Y) ≫ d.adjoint (η_ X Y))).re
    rw [h]
    exact τ.positive _
  faithful Z f hf := by
    have h : η_ X Y ≫ ((f ≫ d.adjoint f) ▷ Y) ≫ d.adjoint (η_ X Y) =
        (η_ X Y ≫ (f ▷ Y)) ≫ d.adjoint (η_ X Y ≫ (f ▷ Y)) := by
      rw [d.adjoint_comp, d.adjoint_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc]
    change τ.toLinear (η_ X Y ≫ ((f ≫ d.adjoint f) ▷ Y) ≫ d.adjoint (η_ X Y)) = 0 at hf
    rw [h] at hf
    have g0 := τ.faithful _ hf
    rw [eq_of_bend_pairing X Y f, g0]
    simp

/-- **Row states pass to the source of an isometry.** -/
def rowOfIsometry {X Y : C} (h : d.toComplexDagger.RowState X) (s : Y ⟶ X)
    (hs : s ≫ d.adjoint s = 𝟙 Y) : d.toComplexDagger.RowState Y where
  functional := h.functional.comp (show (Y ⟶ Y) →ₗ[ℂ] (X ⟶ X) from
    { toFun := fun a => d.adjoint s ≫ a ≫ s
      map_add' := fun a b => by simp only [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c a => by
        simp only [Linear.smul_comp, Linear.comp_smul]
        rfl })
  hermitian a := by
    change h.functional (d.adjoint s ≫ d.adjoint a ≫ s) = star (h.functional (d.adjoint s ≫ a ≫ s))
    rw [← h.hermitian, d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  positive Z f := by
    have e : d.adjoint s ≫ (f ≫ d.adjoint f) ≫ s = (d.adjoint s ≫ f) ≫ d.adjoint (d.adjoint s ≫ f) := by
      rw [d.adjoint_comp, d.adjoint_adjoint]
      simp only [Category.assoc]
    change 0 ≤ (h.functional (d.adjoint s ≫ (f ≫ d.adjoint f) ≫ s)).re
    rw [e]
    exact h.positive Z _
  faithful Z f hf := by
    have e : d.adjoint s ≫ (f ≫ d.adjoint f) ≫ s = (d.adjoint s ≫ f) ≫ d.adjoint (d.adjoint s ≫ f) := by
      rw [d.adjoint_comp, d.adjoint_adjoint]
      simp only [Category.assoc]
    change h.functional (d.adjoint s ≫ (f ≫ d.adjoint f) ≫ s) = 0 at hf
    rw [e] at hf
    have z := h.faithful Z _ hf
    calc f = (s ≫ d.adjoint s) ≫ f := by rw [hs, Category.id_comp]
      _ = 0 := by rw [Category.assoc, z, Limits.comp_zero]

end Generic

namespace CodeOpeningData

open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening Idempotents

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal
attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal
attribute [local instance] component_congruence component_whisker_stable componentPreadditive componentLinear
  componentMonoidal componentBraided component_monoidal_preadditive component_monoidal_linear
  componentRightRigid
attribute [local instance] toExtComponentMonoidal
attribute [local instance] IdempotentCompletion.monoidal karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {χ : K.ComponentDatum} (τ : UnitState (component₂Dagger χ))

/-- The transported duality of a strand word, read with the extras. -/
@[instance_reducible]
def wordPairing₂ (W : Word Unit) :
    ExactPairing ((toExtComponent χ).obj (wQ K χ W)) ((toExtComponent χ).obj (wQ K χ W)ᘁ) :=
  transportedExactPairing (I := toExtComponent χ) (wQ K χ W) ((wQ K χ W)ᘁ)

/-- **Row states of the component with the extras**, through the isometry onto the word of the
idempotent. -/
def component₂Rows (Y : χ.ext.Ambient) : (component₂Dagger χ).toComplexDagger.RowState (objQ₂ Y) :=
  letI := wordPairing₂ (χ := χ) Y.obj.X.word
  rowOfIsometry (rowOfPairing τ _ ((toExtComponent χ).obj (wQ K χ Y.obj.X.word)ᘁ))
    (toWordQ₂ Y) (by rw [adjoint_toWordQ₂, toWordQ₂_fromWordQ₂])

/-- **Row states of the palette with the extras** (the source rows of Lemma 13.33). -/
def palette₂Rows (X : UnitPalette₂ χ) : (paletteDagger₂ χ).toComplexDagger.RowState X :=
  SymPlGH.Decision.Spaces.Fibres.rangeRowState X
    (component₂Rows τ (CategoryTheory.Quotient.as (C := χ.ext.Opened₂) X.obj.X))

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
