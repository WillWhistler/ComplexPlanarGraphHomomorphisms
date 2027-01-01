module

public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
/-!
# The passage through a letter beside the unit, and the bend of an action through a chart (Lemma 15.17)

See Lemma 15.17 (a block acts on `Wᵛ e` and `eW` in the middle by the `C`-actions: through its
chart into the middle pair, then the cap of the letter with its dual) and Section 15 (the mates of the
actions on a piece and on its dual piece).

* `DetectorPassage.pass_tensor_unit`: **the passage through `T ⊗ 𝟙` is the passage through `T`**, conjugated by the
  right unitor of `T` (`DetectorPassage.unitIn`); `DetectorPassage.adjoint_pass_tensor_unit` for its adjoint
  (`DetectorPassage.unitOut`), and `DetectorPassage.adjoint_pass_dual_tensor_unit`: for a passage natural for the
  evaluation of an exact pairing `(T, T')`, the adjoint of the passage through `T' ⊗ 𝟙` is the bend of the passage
  through `T`;
* `chartActR`, `chartActL`: for an exact pairing `(X, Y)` and a chart `F : B ⟶ X ⊗ Y`, the right action of `B` on `Y`
  (`(Y ◁ F)` followed by the evaluation on the first two letters) and the left action of `B` on `X` (`(F ▷ X)` followed
  by the evaluation on the last two letters);
* `letterLeftBend`: the bend of a map `Y ⊗ B ⟶ Y` to a map `B ⊗ X ⟶ X` by the coevaluation and the evaluation;
* `leftBend_chartActR`: **the bend of the right action through a chart is the left action through the same chart**
  (the snake identity of the pairing);
* `rightAdjointMate_unitAct`: **the right adjoint mate of the left action of an element of `B` on `X` is its right
  action on `Y`**, through the same chart.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

section Passage

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

namespace DetectorPassage

/-- A map `X ⊗ T ⟶ T ⊗ X` carried to `X ⊗ (T ⊗ 𝟙) ⟶ (T ⊗ 𝟙) ⊗ X` by the right unitor of `T`. -/
def unitIn (X : DetectorPassage d) (T : C) (f : X.obj ⊗ T ⟶ T ⊗ X.obj) :
    X.obj ⊗ (T ⊗ 𝟙_ C) ⟶ (T ⊗ 𝟙_ C) ⊗ X.obj :=
  (X.obj ◁ (ρ_ T).hom) ≫ f ≫ ((ρ_ T).inv ▷ X.obj)

/-- **The passage of a detector through `T ⊗ 𝟙` is its passage through `T`, conjugated by the right unitor.** -/
theorem pass_tensor_unit (X : DetectorPassage d) (T : C) : X.pass (T ⊗ 𝟙_ C) = X.unitIn T (X.pass T) := by
  first | rw [X.tensor, X.unit, unitIn] | (rw [X.tensor]; dsimp only; rw [X.unit, unitIn])
  have h := rightUnitor_inv_naturality (X.pass T)
  have h' : X.pass T ≫ (ρ_ (T ⊗ X.obj)).inv = (ρ_ (X.obj ⊗ T)).inv ≫ (X.pass T ▷ 𝟙_ C) := h
  calc (α_ X.obj T (𝟙_ C)).inv ≫ X.pass T ▷ 𝟙_ C ≫ (α_ T X.obj (𝟙_ C)).hom ≫
        T ◁ ((ρ_ X.obj).hom ≫ (λ_ X.obj).inv) ≫ (α_ T (𝟙_ C) X.obj).inv
      = (X.obj ◁ (ρ_ T).hom) ≫ ((ρ_ (X.obj ⊗ T)).inv ≫ (X.pass T ▷ 𝟙_ C)) ≫ (ρ_ (T ⊗ X.obj)).hom ≫
          ((ρ_ T).inv ▷ X.obj) := by monoidal
    _ = (X.obj ◁ (ρ_ T).hom) ≫ X.pass T ≫ ((ρ_ T).inv ▷ X.obj) := by
        rw [← h']; simp only [Category.assoc, Iso.inv_hom_id_assoc]

end DetectorPassage

end Passage

section Bends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The right action of `B` on `Y` through a chart** `F : B ⟶ X ⊗ Y` into the pair `X ⊗ Y` of an exact pairing:
the chart beside `Y`, then the evaluation of `Y` with the first letter of the chart. -/
def chartActR (X Y : C) [ExactPairing X Y] {B : C} (F : B ⟶ X ⊗ Y) : Y ⊗ B ⟶ Y :=
  (Y ◁ F) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y) ≫ (λ_ Y).hom

/-- **The left action of `B` on `X` through a chart** `F : B ⟶ X ⊗ Y`: the chart beside `X`, then the evaluation of
the last letter of the chart with `X`. -/
def chartActL (X Y : C) [ExactPairing X Y] {B : C} (F : B ⟶ X ⊗ Y) : B ⊗ X ⟶ X :=
  (F ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom

/-- **The bend of a map `Y ⊗ B ⟶ Y` to a map `B ⊗ X ⟶ X`** for an exact pairing `(X, Y)`: the coevaluation on the
left, the map on its second letter and `B`, and the evaluation of the result with `X`. -/
def letterLeftBend (X Y : C) [ExactPairing X Y] {B : C} (f : Y ⊗ B ⟶ Y) : B ⊗ X ⟶ X :=
  (λ_ (B ⊗ X)).inv ≫ (η_ X Y ▷ (B ⊗ X)) ≫ (α_ X Y (B ⊗ X)).hom ≫ (X ◁ (α_ Y B X).inv) ≫ (X ◁ (f ▷ X)) ≫
    (X ◁ ε_ X Y) ≫ (ρ_ X).hom

/-- **The bend of the right action through a chart is the left action through the same chart** (Lemma 15.17): the snake
identity of the pairing. -/
theorem leftBend_chartActR (X Y : C) [ExactPairing X Y] {B : C} (F : B ⟶ X ⊗ Y) :
    letterLeftBend X Y (chartActR X Y F) = chartActL X Y F := by
  have hs : (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) = (λ_ X).hom ≫ (ρ_ X).inv :=
    ExactPairing.evaluation_coevaluation X Y
  let G : (X ⊗ Y) ⊗ ((X ⊗ Y) ⊗ X) ⟶ X := (α_ X Y ((X ⊗ Y) ⊗ X)).hom ≫ (X ◁ (α_ Y (X ⊗ Y) X).inv) ≫
    (X ◁ ((α_ Y X Y).inv ▷ X)) ≫ (X ◁ ((ε_ X Y ▷ Y) ▷ X)) ≫ (X ◁ ((λ_ Y).hom ▷ X)) ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom
  have s1 : letterLeftBend X Y (chartActR X Y F) =
      (λ_ (B ⊗ X)).inv ≫ (η_ X Y ▷ (B ⊗ X)) ≫ ((X ⊗ Y) ◁ (F ▷ X)) ≫ G := by
    simp only [G, letterLeftBend, chartActR]
    monoidal
  have s2 : (λ_ (B ⊗ X)).inv ≫ (η_ X Y ▷ (B ⊗ X)) ≫ ((X ⊗ Y) ◁ (F ▷ X)) ≫ G =
      (F ▷ X) ≫ (λ_ ((X ⊗ Y) ⊗ X)).inv ≫ (η_ X Y ▷ ((X ⊗ Y) ⊗ X)) ≫ G := by
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have s3 : (λ_ ((X ⊗ Y) ⊗ X)).inv ≫ (η_ X Y ▷ ((X ⊗ Y) ⊗ X)) ≫ G =
      (α_ X Y X).hom ≫ ((λ_ X).inv ▷ (Y ⊗ X)) ≫
        (((η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y)) ▷ (Y ⊗ X)) ≫ ((ρ_ X).hom ▷ (Y ⊗ X)) ≫
          (X ◁ ε_ X Y) ≫ (ρ_ X).hom := by
    simp only [G]
    monoidal
  rw [s1, s2, s3, hs, chartActL]
  monoidal

/-- Two elements of the unit commute past each other: `f ≫ λ⁻¹ ≫ (g ▷ A) = g ≫ ρ⁻¹ ≫ (B ◁ f)`. -/
theorem unit_elements_exchange {A B : C} (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    f ≫ (λ_ A).inv ≫ (g ▷ A) = g ≫ (ρ_ B).inv ≫ (B ◁ f) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange, rightUnitor_inv_naturality_assoc, unitors_inv_equal]

/-- **The mate of the left action of an element through a chart is its right action through the same chart**
(Section 15): for an exact pairing `(X, Y)`, a chart `F : B ⟶ X ⊗ Y` and an element `a : 𝟙 ⟶ B`, the right adjoint
mate of `x ↦ a · x` on `X` is `y ↦ y · a` on `Y`. -/
theorem rightAdjointMate_unitAct (X Y : C) [ExactPairing X Y] {B : C} (F : B ⟶ X ⊗ Y) (a : 𝟙_ C ⟶ B) :
    letI : HasRightDual X := ⟨Y⟩
    ((λ_ X).inv ≫ (a ▷ X) ≫ chartActL X Y F)ᘁ = (ρ_ Y).inv ≫ (Y ◁ a) ≫ chartActR X Y F := by
  let _ : HasRightDual X := ⟨Y⟩
  have hs : (Y ◁ η_ X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y) = (ρ_ Y).hom ≫ (λ_ Y).inv :=
    ExactPairing.coevaluation_evaluation X Y
  let K : Y ⊗ ((X ⊗ Y) ⊗ (X ⊗ Y)) ⟶ Y := (Y ◁ (α_ (X ⊗ Y) X Y).inv) ≫ (Y ◁ ((α_ X Y X).hom ▷ Y)) ≫
    (Y ◁ ((X ◁ ε_ X Y) ▷ Y)) ≫ (Y ◁ ((ρ_ X).hom ▷ Y)) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y) ≫ (λ_ Y).hom
  have s1 : ((λ_ X).inv ≫ (a ▷ X) ≫ chartActL X Y F)ᘁ =
      (ρ_ Y).inv ≫ (Y ◁ (η_ X Y ≫ (λ_ (X ⊗ Y)).inv ≫ ((a ≫ F) ▷ (X ⊗ Y)))) ≫ K := by
    simp only [K, rightAdjointMate, chartActL]
    monoidal
  have s2 := unit_elements_exchange (η_ X Y) (a ≫ F)
  have s3 : (ρ_ Y).inv ≫ (Y ◁ ((a ≫ F) ≫ (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ η_ X Y))) ≫ K =
      (ρ_ Y).inv ≫ (Y ◁ (a ≫ F)) ≫ (α_ Y X Y).inv ≫ ((Y ⊗ X) ◁ (ρ_ Y).inv) ≫
        ((Y ⊗ X) ◁ ((Y ◁ η_ X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y))) ≫ ((Y ⊗ X) ◁ (λ_ Y).hom) ≫
          (ε_ X Y ▷ Y) ≫ (λ_ Y).hom := by
    simp only [K]
    monoidal
  rw [s1, s2, s3, hs, chartActR]
  monoidal

end Bends

end SymPlGH.Decision.Spaces.Pair
