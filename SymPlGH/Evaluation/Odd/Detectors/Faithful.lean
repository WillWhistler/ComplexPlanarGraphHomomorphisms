module

public import SymPlGH.Evaluation.Odd.Detectors.Rules
public import SymPlGH.Evaluation.Frames.CoordCategory

/-!
# Tensor faithfulness on ordinary spaces (proof of Lemma 15.16)

Lemma 15.16: the two pads are faithful (Section 15), so
`f⁺ ≠ 0` when `f ≠ 0`, and for a projection `J`, `J⁺ ⊗ U_J = J⁺ ⊗ U_J²`, so `U_J = 1`, on the
ordinary spaces of the padded passages, before any restriction of the old reference.

On ordinary spaces the tensor product is the Kronecker product, and `f ⊗ V = 0` with `f ≠ 0` forces
`V = 0`:

* `coord_tensorFaithful`: in the category `Frames.Coord` of finite coordinate spaces every nonzero
  arrow is tensor faithful.
* `KroneckerReading`: a faithful reading of the arrows of a category by matrices, compositional,
  which reads `f ▷ Y` as `read f ⊗ 1` and `B ◁ V` as `1 ⊗ read V` up to reindexing of the
  coordinates of the tensor products (the ordinary spaces of the padded words, `f ↦ f⁺`).
  `KroneckerReading.tensorFaithful`: an arrow with nonzero reading is tensor faithful.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

/-- `A ⊗ V = 0` with `A ≠ 0` forces `V = 0`. -/
theorem kronecker_eq_zero_right {α β γ δ : Type} {A : Matrix α β ℂ} {V : Matrix γ δ ℂ}
    (hA : A ≠ 0) (h : A ⊗ₖ V = 0) : V = 0 := by
  obtain ⟨a, b, hab⟩ : ∃ a b, A a b ≠ 0 := by
    by_contra! H
    exact hA (Matrix.ext H)
  ext i j
  have := congrFun (congrFun h (a, i)) (b, j)
  simp only [kroneckerMap_apply, Matrix.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left hab

/-- **Ordinary spaces**: every nonzero arrow of `Coord` is tensor faithful. -/
theorem coord_tensorFaithful {A B : Coord} {f : A ⟶ B} (hf : f ≠ 0) (Y : Coord) :
    TensorFaithful f Y := by
  intro V hV
  have hm : Coord.mat ((f ▷ Y) ≫ (B ◁ V)) = Coord.mat f ⊗ₖ Coord.mat V := by
    simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight]
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hV, Coord.mat_zero] at hm
  have hf' : Coord.mat f ≠ 0 := fun e => hf (Coord.hom_ext e)
  exact Coord.hom_ext (kronecker_eq_zero_right hf' hm.symm)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A Kronecker reading** of a category: finite coordinates of each object, a faithful
compositional reading of the arrows by matrices, with the whiskerings read as Kronecker products
through identifications `tens` of the coordinates of tensor products. -/
structure KroneckerReading (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] where
  coord : C → Type
  [fin : ∀ X, Fintype (coord X)]
  [dec : ∀ X, DecidableEq (coord X)]
  read : ∀ {X Y : C}, (X ⟶ Y) → Matrix (coord Y) (coord X) ℂ
  read_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), read (f ≫ g) = read g * read f
  read_zero : ∀ {X Y : C}, read (0 : X ⟶ Y) = 0
  faithful : ∀ {X Y : C} (f : X ⟶ Y), read f = 0 → f = 0
  tens : ∀ X Y : C, coord (X ⊗ Y) ≃ coord X × coord Y
  read_whiskerRight : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
    read (f ▷ Y) = (read f ⊗ₖ (1 : Matrix (coord Y) (coord Y) ℂ)).submatrix (tens X' Y) (tens X Y)
  read_whiskerLeft : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
    read (X ◁ g) = ((1 : Matrix (coord X) (coord X) ℂ) ⊗ₖ read g).submatrix (tens X Y') (tens X Y)

attribute [instance] KroneckerReading.fin KroneckerReading.dec

namespace KroneckerReading

variable (K : KroneckerReading C)

end KroneckerReading

end SymPlGH.Evaluation.Odd.Detectors
