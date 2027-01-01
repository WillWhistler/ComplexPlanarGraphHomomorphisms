module

public import SymPlGH.Decision.Spaces.Pair.ChartElementStar

/-!
# The one-letter actions of two blocks by one element of the middle pair (Lemma 15.17)

See Lemma 15.17 (each block is brought past the letter by its half-passage and acts on `Wᵛ e` and
`eW` in the middle by the `C`-actions, the second block first; the right action of the lifted opposite is the
turned left action).

For an exact pairing `(X, Y)`:

* `twoBlockChart`: **the chart of two blocks into the middle pair**, the cross `c`, the charts of the blocks and the
  product of the middle pair `pairMidProd`;
* `elementActR_pair`, `elementActL_pair`: **two chart actions in turn are the action of the product of the charts**:
  the right actions on `Y` of the second and then the first block on an element of `B₂ ⊗ B₁` are the right action of
  its image in the middle pair, and the left actions on `X` of the first and then the second block are the left action
  of the same image;
* `twoBlock_elementActs`: **the turned actions of two blocks on an element passing them are the actions of one
  element of the middle pair**: when an element `a` of `B₁ ⊗ B₂` passes the cable of the passages of the blocks
  through `Y` and the cable of the returns over `X`, and the passage of the first block is natural for the chart action
  of the second (through crosses `c`, `c'` agreeing on `a`), the turned right action of the blocks on `Y` and their
  turned left action on `X` beside `a` are the actions `elementActR`, `elementActL` of the image `a φ` of `a` in the
  middle pair, `φ = twoBlockChart c F₁ F₂`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The chart of two blocks into the middle pair**: the cross `c` to `B₂ ⊗ B₁`, the charts of the blocks, and the
product of the middle pair (`pairMidProd`). -/
def twoBlockChart (X Y : C) [ExactPairing X Y] {B₁ B₂ : C} (c : B₁ ⊗ B₂ ⟶ B₂ ⊗ B₁) (F₁ : B₁ ⟶ X ⊗ Y)
    (F₂ : B₂ ⟶ X ⊗ Y) : B₁ ⊗ B₂ ⟶ X ⊗ Y :=
  c ≫ (F₂ ⊗ₘ F₁) ≫ pairMidProd X Y

/-- The right action through a chart is the chart followed by the right action through the identity chart. -/
theorem chartActR_eq_comp (X Y : C) [ExactPairing X Y] {B : C} (F : B ⟶ X ⊗ Y) :
    chartActR X Y F = (Y ◁ F) ≫ chartActR X Y (𝟙 (X ⊗ Y)) := by
  simp only [chartActR, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The left action through a chart is the chart followed by the left action through the identity chart. -/
theorem chartActL_eq_comp (X Y : C) [ExactPairing X Y] {B : C} (F : B ⟶ X ⊗ Y) :
    chartActL X Y F = (F ▷ X) ≫ chartActL X Y (𝟙 (X ⊗ Y)) := by
  simp only [chartActL, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- Two right actions of the middle pair in turn are the right action of the product. -/
theorem chartActR_id_pair (X Y : C) [ExactPairing X Y] :
    (α_ Y (X ⊗ Y) (X ⊗ Y)).inv ≫ (chartActR X Y (𝟙 (X ⊗ Y)) ▷ (X ⊗ Y)) ≫ chartActR X Y (𝟙 (X ⊗ Y)) =
      (Y ◁ pairMidProd X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y) ≫ (λ_ Y).hom := by
  let s : Y ⊗ ((X ⊗ Y) ⊗ (X ⊗ Y)) ⟶ (Y ⊗ X) ⊗ ((Y ⊗ X) ⊗ Y) :=
    (Y ◁ (α_ X Y (X ⊗ Y)).hom) ≫ (α_ Y X (Y ⊗ (X ⊗ Y))).inv ≫ ((Y ⊗ X) ◁ (α_ Y X Y).inv)
  have e1 : (α_ Y (X ⊗ Y) (X ⊗ Y)).inv ≫ (chartActR X Y (𝟙 (X ⊗ Y)) ▷ (X ⊗ Y)) ≫ chartActR X Y (𝟙 (X ⊗ Y)) =
      s ≫ (ε_ X Y ▷ ((Y ⊗ X) ⊗ Y)) ≫ (𝟙_ C ◁ (ε_ X Y ▷ Y)) ≫ (λ_ (𝟙_ C ⊗ Y)).hom ≫ (λ_ Y).hom := by
    simp only [s, chartActR]
    monoidal
  have e2 : (Y ◁ pairMidProd X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y) ≫ (λ_ Y).hom =
      s ≫ ((Y ⊗ X) ◁ (ε_ X Y ▷ Y)) ≫ (ε_ X Y ▷ (𝟙_ C ⊗ Y)) ≫ (λ_ (𝟙_ C ⊗ Y)).hom ≫ (λ_ Y).hom := by
    simp only [s, pairMidProd]
    monoidal
  rw [e1, e2, whisker_exchange_assoc]

/-- Two left actions of the middle pair in turn are the left action of the product. -/
theorem chartActL_id_pair (X Y : C) [ExactPairing X Y] :
    (α_ (X ⊗ Y) (X ⊗ Y) X).hom ≫ ((X ⊗ Y) ◁ chartActL X Y (𝟙 (X ⊗ Y))) ≫ chartActL X Y (𝟙 (X ⊗ Y)) =
      (pairMidProd X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom := by
  let s : ((X ⊗ Y) ⊗ (X ⊗ Y)) ⊗ X ⟶ (X ⊗ (Y ⊗ X)) ⊗ (Y ⊗ X) :=
    ((α_ X Y (X ⊗ Y)).hom ▷ X) ≫ ((X ◁ (α_ Y X Y).inv) ▷ X) ≫ (α_ X ((Y ⊗ X) ⊗ Y) X).hom ≫
      (X ◁ (α_ (Y ⊗ X) Y X).hom) ≫ (α_ X (Y ⊗ X) (Y ⊗ X)).inv
  have e1 : (α_ (X ⊗ Y) (X ⊗ Y) X).hom ≫ ((X ⊗ Y) ◁ chartActL X Y (𝟙 (X ⊗ Y))) ≫ chartActL X Y (𝟙 (X ⊗ Y)) =
      s ≫ ((X ⊗ (Y ⊗ X)) ◁ ε_ X Y) ≫ ((X ◁ ε_ X Y) ▷ 𝟙_ C) ≫ (ρ_ (X ⊗ 𝟙_ C)).hom ≫ (ρ_ X).hom := by
    simp only [s, chartActL]
    monoidal
  have e2 : (pairMidProd X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom =
      s ≫ ((X ◁ ε_ X Y) ▷ (Y ⊗ X)) ≫ ((X ⊗ 𝟙_ C) ◁ ε_ X Y) ≫ (ρ_ (X ⊗ 𝟙_ C)).hom ≫ (ρ_ X).hom := by
    simp only [s, pairMidProd]
    monoidal
  rw [e1, e2, whisker_exchange_assoc]

/-- **Two right chart actions in turn are the right action of the product of the charts** (Lemma 15.17): on an
element `a` of `B₂ ⊗ B₁`, the right action on `Y` through `F₂` and then through `F₁` is the right action of
`a (F₂ ⊗ F₁)` multiplied in the middle pair. -/
theorem elementActR_pair (X Y : C) [ExactPairing X Y] {B₁ B₂ : C} (F₁ : B₁ ⟶ X ⊗ Y) (F₂ : B₂ ⟶ X ⊗ Y)
    (a : 𝟙_ C ⟶ B₂ ⊗ B₁) :
    (ρ_ Y).inv ≫ (Y ◁ a) ≫ (α_ Y B₂ B₁).inv ≫ (chartActR X Y F₂ ▷ B₁) ≫ chartActR X Y F₁ =
      elementActR X Y (a ≫ (F₂ ⊗ₘ F₁) ≫ pairMidProd X Y) := by
  have h1 : (α_ Y B₂ B₁).inv ≫ (chartActR X Y F₂ ▷ B₁) ≫ chartActR X Y F₁ =
      (Y ◁ (F₂ ⊗ₘ F₁)) ≫ (α_ Y (X ⊗ Y) (X ⊗ Y)).inv ≫ (chartActR X Y (𝟙 (X ⊗ Y)) ▷ (X ⊗ Y)) ≫
        chartActR X Y (𝟙 (X ⊗ Y)) := by
    rw [chartActR_eq_comp X Y F₂, chartActR_eq_comp X Y F₁, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, MonoidalCategory.tensorHom_def]
    monoidal
  rw [h1, chartActR_id_pair, elementActR]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **Two left chart actions in turn are the left action of the product of the charts** (Lemma 15.17): on an
element `a` of `B₂ ⊗ B₁`, the left action on `X` through `F₁` and then through `F₂` is the left action of
`a (F₂ ⊗ F₁)` multiplied in the middle pair. -/
theorem elementActL_pair (X Y : C) [ExactPairing X Y] {B₁ B₂ : C} (F₁ : B₁ ⟶ X ⊗ Y) (F₂ : B₂ ⟶ X ⊗ Y)
    (a : 𝟙_ C ⟶ B₂ ⊗ B₁) :
    (λ_ X).inv ≫ (a ▷ X) ≫ (α_ B₂ B₁ X).hom ≫ (B₂ ◁ chartActL X Y F₁) ≫ chartActL X Y F₂ =
      elementActL X Y (a ≫ (F₂ ⊗ₘ F₁) ≫ pairMidProd X Y) := by
  have h1 : (α_ B₂ B₁ X).hom ≫ (B₂ ◁ chartActL X Y F₁) ≫ chartActL X Y F₂ =
      ((F₂ ⊗ₘ F₁) ▷ X) ≫ (α_ (X ⊗ Y) (X ⊗ Y) X).hom ≫ ((X ⊗ Y) ◁ chartActL X Y (𝟙 (X ⊗ Y))) ≫
        chartActL X Y (𝟙 (X ⊗ Y)) := by
    rw [chartActL_eq_comp X Y F₁, chartActL_eq_comp X Y F₂, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, MonoidalCategory.tensorHom_def']
    monoidal
  rw [h1, chartActL_id_pair, elementActL]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

section TwoBlocks

variable (X Y : C) [ExactPairing X Y] {B₁ B₂ : C} (p₁ : B₁ ⊗ Y ⟶ Y ⊗ B₁) (p₂ : B₂ ⊗ Y ⟶ Y ⊗ B₂)
  (q₁ : X ⊗ B₁ ⟶ B₁ ⊗ X) (q₂ : X ⊗ B₂ ⟶ B₂ ⊗ X) (F₁ : B₁ ⟶ X ⊗ Y) (F₂ : B₂ ⟶ X ⊗ Y)

/-- **The turned right action of two blocks on `Y`**: the second block passes `Y` by `p₂` and acts through its
chart, then the first. -/
def twoBlockSideR : (B₁ ⊗ B₂) ⊗ Y ⟶ Y :=
  (α_ B₁ B₂ Y).hom ≫ (B₁ ◁ (p₂ ≫ chartActR X Y F₂)) ≫ p₁ ≫ chartActR X Y F₁

/-- **The turned left action of two blocks on `X`**: the first block returns over `X` by `q₁` and acts through its
chart, then the second. -/
def twoBlockSideL : X ⊗ (B₁ ⊗ B₂) ⟶ X :=
  (α_ X B₁ B₂).inv ≫ ((q₁ ≫ chartActL X Y F₁) ▷ B₂) ≫ q₂ ≫ chartActL X Y F₂

variable {X Y p₁ p₂ q₁ q₂ F₁ F₂}

/-- **The turned actions of two blocks on an element passing them are the actions of one element of the middle
pair** (Lemma 15.17): under the passing of `a` through the cables of the passages and of the returns, and
the naturality of the passage of the first block for the chart action of the second through crosses `c`, `c'` that
agree on `a`, both turned actions beside `a` are the actions of `a c (F₂ ⊗ F₁)` multiplied in the middle pair. -/
theorem twoBlock_elementActs (a : 𝟙_ C ⟶ B₁ ⊗ B₂) (c c' : B₁ ⊗ B₂ ⟶ B₂ ⊗ B₁)
    (hP : (a ▷ Y) ≫ (α_ B₁ B₂ Y).hom ≫ (B₁ ◁ p₂) ≫ (α_ B₁ Y B₂).inv ≫ (p₁ ▷ B₂) ≫ (α_ Y B₁ B₂).hom =
      (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ a))
    (hN : (B₁ ◁ chartActR X Y F₂) ≫ p₁ =
      (α_ B₁ Y B₂).inv ≫ (p₁ ▷ B₂) ≫ (α_ Y B₁ B₂).hom ≫ (Y ◁ c) ≫ (α_ Y B₂ B₁).inv ≫ (chartActR X Y F₂ ▷ B₁))
    (hP' : (X ◁ a) ≫ (α_ X B₁ B₂).inv ≫ (q₁ ▷ B₂) ≫ (α_ B₁ X B₂).hom ≫ (B₁ ◁ q₂) ≫ (α_ B₁ B₂ X).inv =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ (a ▷ X))
    (hN' : (chartActL X Y F₁ ▷ B₂) ≫ q₂ =
      (α_ B₁ X B₂).hom ≫ (B₁ ◁ q₂) ≫ (α_ B₁ B₂ X).inv ≫ (c' ▷ X) ≫ (α_ B₂ B₁ X).hom ≫ (B₂ ◁ chartActL X Y F₁))
    (hc : a ≫ c = a ≫ c') :
    (λ_ Y).inv ≫ (a ▷ Y) ≫ twoBlockSideR X Y p₁ p₂ F₁ F₂ = elementActR X Y (a ≫ twoBlockChart X Y c F₁ F₂) ∧
      (ρ_ X).inv ≫ (X ◁ a) ≫ twoBlockSideL X Y q₁ q₂ F₁ F₂ =
        elementActL X Y (a ≫ twoBlockChart X Y c F₁ F₂) := by
  have hφ : a ≫ twoBlockChart X Y c F₁ F₂ = (a ≫ c) ≫ (F₂ ⊗ₘ F₁) ≫ pairMidProd X Y := by
    simp only [twoBlockChart, Category.assoc]
  constructor
  · have e : (a ▷ Y) ≫ twoBlockSideR X Y p₁ p₂ F₁ F₂ =
        (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ (a ≫ c)) ≫ (α_ Y B₂ B₁).inv ≫ (chartActR X Y F₂ ▷ B₁) ≫
          chartActR X Y F₁ := by
      unfold twoBlockSideR
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [reassoc_of% hN, reassoc_of% hP]
    rw [e, Iso.inv_hom_id_assoc, hφ]
    exact elementActR_pair X Y F₁ F₂ (a ≫ c)
  · have e : (X ◁ a) ≫ twoBlockSideL X Y q₁ q₂ F₁ F₂ =
        (ρ_ X).hom ≫ (λ_ X).inv ≫ ((a ≫ c') ▷ X) ≫ (α_ B₂ B₁ X).hom ≫ (B₂ ◁ chartActL X Y F₁) ≫
          chartActL X Y F₂ := by
      unfold twoBlockSideL
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      rw [reassoc_of% hN', reassoc_of% hP']
    rw [e, Iso.inv_hom_id_assoc, ← hc, hφ]
    exact elementActL_pair X Y F₁ F₂ (a ≫ c)

end TwoBlocks

end SymPlGH.Decision.Spaces.Pair
