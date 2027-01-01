module

public import SymPlGH.Evaluation.Odd.Fine.BalDetector
public import SymPlGH.Evaluation.Odd.Chains.ChainPad

/-!
# The passage of a pair through an object, and its interchange with the cable over a product

Lemma 13.19, Lemma 15.16 (the passage of
`D ⊗ D` through every word, cabled from the letters), Lemma 15.17 (the passage of a pair through
the third letter).

* `padPair x y` (the pads of two letters, cabled) is the passage of `X ⊗ Y` through `U` from the passages of
  its factors, the second factor first;
* `padPair_cablePass'`: **passing a pair through `U ⊗ W` letter by letter is passing each factor through
  `U ⊗ W`**;
* `padPair_conj_left`, `padPair_conj_right`, `cablePass'_conj`, `cablePass'_proj`: the passages of maps
  conjugated by maps of the passing objects, with the junctions of a cable closed by a projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Chains (padPair)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- **Passing a pair through `U ⊗ W` letter by letter is passing each factor through `U ⊗ W`.** -/
theorem padPair_cablePass' {X Y U W : C} (a₁ : X ⊗ U ⟶ U ⊗ X) (b₁ : X ⊗ W ⟶ W ⊗ X) (a₂ : Y ⊗ U ⟶ U ⊗ Y)
    (b₂ : Y ⊗ W ⟶ W ⊗ Y) :
    padPair (cablePass' a₁ b₁) (cablePass' a₂ b₂) = cablePass' (padPair a₁ a₂) (padPair b₁ b₂) := by
  unfold padPair cablePass'
  calc _ = ((α_ _ _ _).hom ≫ X ◁ (α_ _ _ _).inv ≫ X ◁ a₂ ▷ W ≫ X ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        ((X ⊗ U) ◁ b₂ ≫ a₁ ▷ (W ⊗ Y)) ≫
        ((α_ _ _ _).hom ≫ U ◁ (α_ _ _ _).inv ≫ U ◁ b₁ ▷ Y ≫ U ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) := by
        monoidal
    _ = ((α_ _ _ _).hom ≫ X ◁ (α_ _ _ _).inv ≫ X ◁ a₂ ▷ W ≫ X ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫
        (a₁ ▷ (Y ⊗ W) ≫ (U ⊗ X) ◁ b₂) ≫
        ((α_ _ _ _).hom ≫ U ◁ (α_ _ _ _).inv ≫ U ◁ b₁ ▷ Y ≫ U ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- A map of the second passing factor conjugating its passage comes out of the passage of the pair. -/
theorem padPair_conj_right {X Y L U : C} (x : X ⊗ U ⟶ U ⊗ X) (g : L ⟶ Y) (y : Y ⊗ U ⟶ U ⊗ Y) (g' : Y ⟶ L) :
    padPair x ((g ▷ U) ≫ y ≫ (U ◁ g')) = ((X ◁ g) ▷ U) ≫ padPair x y ≫ (U ◁ (X ◁ g')) := by
  unfold padPair
  calc _ = ((X ◁ g) ▷ U) ≫ (α_ X Y U).hom ≫ X ◁ y ≫ (α_ X U Y).inv ≫ ((X ⊗ U) ◁ g' ≫ x ▷ L) ≫
        (α_ U X L).hom := by monoidal
    _ = ((X ◁ g) ▷ U) ≫ (α_ X Y U).hom ≫ X ◁ y ≫ (α_ X U Y).inv ≫ (x ▷ Y ≫ (U ⊗ X) ◁ g') ≫
        (α_ U X L).hom := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- A map of the first passing factor conjugating its passage comes out of the passage of the pair. -/
theorem padPair_conj_left {X Y L U : C} (f : L ⟶ X) (x : X ⊗ U ⟶ U ⊗ X) (f' : X ⟶ L) (y : Y ⊗ U ⟶ U ⊗ Y) :
    padPair ((f ▷ U) ≫ x ≫ (U ◁ f')) y = ((f ▷ Y) ▷ U) ≫ padPair x y ≫ (U ◁ (f' ▷ Y)) := by
  unfold padPair
  calc _ = (α_ L Y U).hom ≫ (L ◁ y ≫ f ▷ (U ⊗ Y)) ≫ (α_ X U Y).inv ≫ x ▷ Y ≫ (α_ U X Y).hom ≫ U ◁ (f' ▷ Y) := by
        monoidal
    _ = (α_ L Y U).hom ≫ (f ▷ (Y ⊗ U) ≫ X ◁ y) ≫ (α_ X U Y).inv ≫ x ▷ Y ≫ (α_ U X Y).hom ≫ U ◁ (f' ▷ Y) := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- **The junction of a cable conjugated by an isometry**: when the second passage absorbs the projection `g' ≫ g`
of the junction, the conjugating maps come out of the cable. -/
theorem cablePass'_conj {Z L U W : C} (g : L ⟶ Z) (g' : Z ⟶ L) (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z)
    (hb : ((g' ≫ g) ▷ W) ≫ b = b) :
    cablePass' ((g ▷ U) ≫ a ≫ (U ◁ g')) ((g ▷ W) ≫ b ≫ (W ◁ g')) = (g ▷ (U ⊗ W)) ≫ cablePass' a b ≫ ((U ⊗ W) ◁ g') := by
  unfold cablePass'
  calc _ = (g ▷ (U ⊗ W)) ≫ (α_ Z U W).inv ≫ a ▷ W ≫ (α_ U Z W).hom ≫ U ◁ (((g' ≫ g) ▷ W) ≫ b) ≫
        (α_ U W Z).inv ≫ (U ⊗ W) ◁ g' := by monoidal
    _ = _ := by rw [hb]; monoidal

/-- **The junction of a cable closed by a projection**: passages compressed by a projection `p` on both sides, the
second commuting with `p`, cable to the compression of the cable. -/
theorem cablePass'_proj {Z U W : C} (p : Z ⟶ Z) (hp : p ≫ p = p) (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z)
    (hb : (p ▷ W) ≫ b = b ≫ (W ◁ p)) :
    cablePass' ((p ▷ U) ≫ a ≫ (U ◁ p)) ((p ▷ W) ≫ b ≫ (W ◁ p)) = (p ▷ (U ⊗ W)) ≫ cablePass' a b ≫ ((U ⊗ W) ◁ p) := by
  unfold cablePass'
  calc _ = (p ▷ (U ⊗ W)) ≫ (α_ Z U W).inv ≫ a ▷ W ≫ (α_ U Z W).hom ≫
        U ◁ ((((p ≫ p) ▷ W) ≫ b) ≫ (W ◁ p)) ≫ (α_ U W Z).inv := by monoidal
    _ = (p ▷ (U ⊗ W)) ≫ (α_ Z U W).inv ≫ a ▷ W ≫ (α_ U Z W).hom ≫
        U ◁ (b ≫ (W ◁ (p ≫ p))) ≫ (α_ U W Z).inv := by
        rw [hp, hb, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hp]
    _ = _ := by rw [hp]; monoidal

end SymPlGH.Evaluation.Odd.Fine
