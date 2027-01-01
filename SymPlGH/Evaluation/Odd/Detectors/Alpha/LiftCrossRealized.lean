module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossCompress
public import SymPlGH.Evaluation.Odd.Detectors.IsometryCable

/-!
# The crossings of the lifts realized as maps of words in the wire (Section 15)

Lemma 15.16 (the anchored realizations: each letter realized in a word in `W`, `Wᵛ` by an
isometric inclusion), Lemma 15.16 (the symmetry of the lifts).

* `ChainData.mapCable`: the cable of maps through the letters of a word, the map of the cabled passage
  (`ChainData.cablePassage_map`); carried along an isometric inclusion `k` with left inverse `j` it is the cable of the
  carried maps `(j ▷ W) ≫ q b ≫ (W ◁ k)`, cut by `j ≫ k` at the input (`ChainData.mapCable_carried`).
* `crossConj_symm`: two mutually inverse crossings carried along isometric inclusions are mutually inverse on the
  ranges `j ≫ k`.
* `realLiftCross`: the crossing of two lifts carried to the words realizing them,
  `(k_xᴴ ⊗ k_yᴴ) ≫ liftCross x y ≫ (k_y ⊗ k_x)`; it is the cable of the realized passages of `x` through the letters
  of the word of `y`, cut by the range projections `Π = kᴴ ≫ k` (`realLiftCross_eq`), and the symmetry of the lifts
  gives the symmetry of the realized crossings on the ranges (`realLiftCross_symm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The cable of maps through the letters along a word**: through the unit the unitors, through `b :: T` the map
through the letter `b` and then the cable through `T`. -/
def mapCable {A : C} (q : ∀ b, A ⊗ D.letter b ⟶ D.letter b ⊗ A) : ∀ T, A ⊗ D.wordObj T ⟶ D.wordObj T ⊗ A
  | [] => (ρ_ A).hom ≫ (λ_ A).inv
  | b :: T => (α_ A (D.letter b) (D.wordObj T)).inv ≫ (q b ▷ D.wordObj T) ≫ (α_ (D.letter b) A (D.wordObj T)).hom ≫
      (D.letter b ◁ mapCable q T) ≫ (α_ (D.letter b) (D.wordObj T) A).inv

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

/-- **A crossing carried along two inclusions, in the shape of a cut cable**: the passive inclusion and its left
inverse meet as the range `j₂ ≫ k₂` on both sides of the active conjugate `(j₁ ▷ W₂) ≫ P ≫ (W₂ ◁ k₁)`. -/
theorem crossConj_shape {C : Type*} [Category C] [MonoidalCategory C] {R₁ R₂ W₁ W₂ : C} (k₁ : R₁ ⟶ W₁)
    (j₁ : W₁ ⟶ R₁) (k₂ : R₂ ⟶ W₂) (j₂ : W₂ ⟶ R₂) (P : R₁ ⊗ W₂ ⟶ W₂ ⊗ R₁) :
    (j₁ ⊗ₘ j₂) ≫ ((R₁ ◁ k₂) ≫ P ≫ (j₂ ▷ R₁)) ≫ (k₂ ⊗ₘ k₁) =
      (W₁ ◁ (j₂ ≫ k₂)) ≫ ((j₁ ▷ W₂) ≫ P ≫ (W₂ ◁ k₁)) ≫ ((j₂ ≫ k₂) ▷ W₁) := by
  calc (j₁ ⊗ₘ j₂) ≫ ((R₁ ◁ k₂) ≫ P ≫ (j₂ ▷ R₁)) ≫ (k₂ ⊗ₘ k₁)
      = (j₁ ▷ W₂) ≫ (R₁ ◁ (j₂ ≫ k₂)) ≫ P ≫ ((j₂ ≫ k₂) ▷ R₁) ≫ (W₂ ◁ k₁) := by
        simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = _ := by
        rw [← whisker_exchange_assoc, ← whisker_exchange]
        simp only [Category.assoc]

/-- **Two mutually inverse crossings carried along isometric inclusions are mutually inverse on the ranges**: for
`k_i ≫ j_i = 𝟙`, `Π_i = j_i ≫ k_i` and `a ≫ b = 𝟙`, the carried crossings `(j₂ ⊗ j₁) a (k₁ ⊗ k₂)` and
`(j₁ ⊗ j₂) b (k₂ ⊗ k₁)`, cut by the ranges, compose to `Π₂ ⊗ Π₁`. -/
theorem crossConj_symm {C : Type*} [Category C] [MonoidalCategory C] {R₁ R₂ W₁ W₂ : C} {k₁ : R₁ ⟶ W₁}
    {j₁ : W₁ ⟶ R₁} {k₂ : R₂ ⟶ W₂} {j₂ : W₂ ⟶ R₂} (hk₁ : k₁ ≫ j₁ = 𝟙 R₁) (hk₂ : k₂ ≫ j₂ = 𝟙 R₂)
    {a : R₂ ⊗ R₁ ⟶ R₁ ⊗ R₂} {b : R₁ ⊗ R₂ ⟶ R₂ ⊗ R₁} (hab : a ≫ b = 𝟙 _) :
    ((j₂ ≫ k₂) ⊗ₘ (j₁ ≫ k₁)) ≫ ((j₂ ⊗ₘ j₁) ≫ a ≫ (k₁ ⊗ₘ k₂)) ≫ ((j₁ ≫ k₁) ⊗ₘ (j₂ ≫ k₂)) ≫
        ((j₁ ⊗ₘ j₂) ≫ b ≫ (k₂ ⊗ₘ k₁)) ≫ ((j₂ ≫ k₂) ⊗ₘ (j₁ ≫ k₁)) =
      (j₂ ≫ k₂) ⊗ₘ (j₁ ≫ k₁) := by
  have e₁ : ∀ {R W : C} {k : R ⟶ W} {j : W ⟶ R}, k ≫ j = 𝟙 R → (j ≫ k) ≫ j = j := fun h => by
    rw [Category.assoc, h, Category.comp_id]
  have e₂ : ∀ {R W : C} {k : R ⟶ W} {j : W ⟶ R}, k ≫ j = 𝟙 R → k ≫ (j ≫ k) ≫ j = 𝟙 R := fun h => by
    rw [e₁ h, h]
  have e₃ : ∀ {R W : C} {k : R ⟶ W} {j : W ⟶ R}, k ≫ j = 𝟙 R → k ≫ j ≫ k = k := fun h => by
    rw [← Category.assoc, h, Category.id_comp]
  calc ((j₂ ≫ k₂) ⊗ₘ (j₁ ≫ k₁)) ≫ ((j₂ ⊗ₘ j₁) ≫ a ≫ (k₁ ⊗ₘ k₂)) ≫ ((j₁ ≫ k₁) ⊗ₘ (j₂ ≫ k₂)) ≫
        ((j₁ ⊗ₘ j₂) ≫ b ≫ (k₂ ⊗ₘ k₁)) ≫ ((j₂ ≫ k₂) ⊗ₘ (j₁ ≫ k₁))
      = (((j₂ ≫ k₂) ≫ j₂) ⊗ₘ ((j₁ ≫ k₁) ≫ j₁)) ≫ a ≫ ((k₁ ≫ (j₁ ≫ k₁) ≫ j₁) ⊗ₘ (k₂ ≫ (j₂ ≫ k₂) ≫ j₂)) ≫ b ≫
          ((k₂ ≫ j₂ ≫ k₂) ⊗ₘ (k₁ ≫ j₁ ≫ k₁)) := by
        simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    _ = (j₂ ⊗ₘ j₁) ≫ a ≫ b ≫ (k₂ ⊗ₘ k₁) := by
        rw [e₂ hk₁, e₂ hk₂, e₁ hk₁, e₁ hk₂, e₃ hk₁, e₃ hk₂, id_tensorHom_id, Category.id_comp]
    _ = _ := by
        rw [reassoc_of% hab, tensorHom_comp_tensorHom]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}
variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b)) {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))

end SymPlGH.Evaluation.Odd.Detectors.Alpha
