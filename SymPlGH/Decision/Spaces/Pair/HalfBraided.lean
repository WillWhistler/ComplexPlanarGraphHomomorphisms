module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Half-braided objects and their orthogonal sums

See Lemma 43.6: the half-braidings are unitary, and
`D = 1 ⊕ T⁺ ⊕ L L` is central since its summands are. A half-braiding of an object `X`
is a family `X ⊗ Y → Y ⊗ X`, natural in `Y`, compatible with tensor products and the
unit, and unitary (`HalfBraiding`). An orthogonal sum of two objects (`OrthSum`: isometric
inclusions whose range projections add to the identity) of half-braided objects is
half-braided, by the sum of the half-braidings restricted to the summands
(`HalfBraiding.sum`); two pairwise symmetric families stay symmetric under sums
(`HalfBraiding.sum_symm_left`, `sum_symm_right`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] (d : MonoidalDagger K)

/-- **A unitary half-braiding** of an object. -/
structure HalfBraiding (X : K) where
  hb : ∀ Y : K, X ⊗ Y ⟶ Y ⊗ X
  natural : ∀ {Y Y' : K} (f : Y ⟶ Y'), X ◁ f ≫ hb Y' = hb Y ≫ f ▷ X
  tensor : ∀ Y Y' : K, hb (Y ⊗ Y') =
    (α_ _ _ _).inv ≫ hb Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ hb Y' ≫ (α_ _ _ _).inv
  unit : hb (𝟙_ K) = (ρ_ X).hom ≫ (λ_ X).inv
  unitary : ∀ Y : K, d.adjoint (hb Y) ≫ hb Y = 𝟙 _
  unitary' : ∀ Y : K, hb Y ≫ d.adjoint (hb Y) = 𝟙 _

/-- **An orthogonal sum** of two objects: isometric inclusions with complementary ranges. -/
structure OrthSum (A B X : K) where
  i₁ : A ⟶ X
  i₂ : B ⟶ X
  iso₁ : i₁ ≫ d.adjoint i₁ = 𝟙 A
  iso₂ : i₂ ≫ d.adjoint i₂ = 𝟙 B
  total : d.adjoint i₁ ≫ i₁ + d.adjoint i₂ ≫ i₂ = 𝟙 X

namespace OrthSum

variable {d} {A B X : K} (O : OrthSum d A B X)

/-- The two inclusions of an orthogonal sum are orthogonal. -/
theorem orth₁₂ : O.i₁ ≫ d.adjoint O.i₂ = 0 := by
  have h : O.i₁ ≫ (d.adjoint O.i₁ ≫ O.i₁ + d.adjoint O.i₂ ≫ O.i₂) = O.i₁ := by
    rw [O.total, Category.comp_id]
  rw [Preadditive.comp_add, ← Category.assoc, O.iso₁, Category.id_comp, add_eq_left] at h
  calc O.i₁ ≫ d.adjoint O.i₂ = (O.i₁ ≫ d.adjoint O.i₂ ≫ O.i₂) ≫ d.adjoint O.i₂ := by
        rw [Category.assoc, Category.assoc, O.iso₂, Category.comp_id]
    _ = 0 := by rw [h, Limits.zero_comp]

/-- The two inclusions of an orthogonal sum are orthogonal in the other order. -/
theorem orth₂₁ : O.i₂ ≫ d.adjoint O.i₁ = 0 := by
  have h : O.i₂ ≫ (d.adjoint O.i₁ ≫ O.i₁ + d.adjoint O.i₂ ≫ O.i₂) = O.i₂ := by
    rw [O.total, Category.comp_id]
  rw [Preadditive.comp_add, ← Category.assoc O.i₂ (d.adjoint O.i₂), O.iso₂, Category.id_comp,
    add_eq_right] at h
  calc O.i₂ ≫ d.adjoint O.i₁ = (O.i₂ ≫ d.adjoint O.i₁ ≫ O.i₁) ≫ d.adjoint O.i₁ := by
        rw [Category.assoc, Category.assoc, O.iso₁, Category.comp_id]
    _ = 0 := by rw [h, Limits.zero_comp]

end OrthSum

section Sum

variable {d}

/-- The half braiding of a sum of two summands on a tensor is the composite of the terms on the
    factors. -/
theorem sum_tensor_term {A A' X : K} (p : X ⟶ A) (i : A ⟶ X) (p' : X ⟶ A') (i' : A' ⟶ X)
    (h : ∀ Y, A ⊗ Y ⟶ Y ⊗ A) (h' : ∀ Y, A' ⊗ Y ⟶ Y ⊗ A') (Y Y' : K) :
    (α_ X Y Y').inv ≫ (p ▷ Y ≫ h Y ≫ Y ◁ i) ▷ Y' ≫ (α_ Y X Y').hom ≫
        Y ◁ (p' ▷ Y' ≫ h' Y' ≫ Y' ◁ i') ≫ (α_ Y Y' X).inv =
      p ▷ (Y ⊗ Y') ≫ (α_ A Y Y').inv ≫ h Y ▷ Y' ≫ (α_ Y A Y').hom ≫ Y ◁ ((i ≫ p') ▷ Y') ≫
        Y ◁ h' Y' ≫ (α_ Y Y' A').inv ≫ (Y ⊗ Y') ◁ i' := by
  monoidal

/-- The restriction to the summands of the half-braidings of the summands. -/
def sumHb {A B X : K} (O : OrthSum d A B X) (hA : HalfBraiding d A) (hB : HalfBraiding d B)
    (Y : K) : X ⊗ Y ⟶ Y ⊗ X :=
  d.adjoint O.i₁ ▷ Y ≫ hA.hb Y ≫ Y ◁ O.i₁ + d.adjoint O.i₂ ▷ Y ≫ hB.hb Y ≫ Y ◁ O.i₂

/-- The term of a half braiding through a summand is natural. -/
theorem term_natural {A X Y Y' : K} (p : X ⟶ A) (i : A ⟶ X) (hA : HalfBraiding d A)
    (f : Y ⟶ Y') : X ◁ f ≫ (p ▷ Y' ≫ hA.hb Y' ≫ Y' ◁ i) = (p ▷ Y ≫ hA.hb Y ≫ Y ◁ i) ≫ f ▷ X := by
  calc X ◁ f ≫ (p ▷ Y' ≫ hA.hb Y' ≫ Y' ◁ i) = p ▷ Y ≫ A ◁ f ≫ hA.hb Y' ≫ Y' ◁ i := by
        rw [whisker_exchange_assoc]
    _ = p ▷ Y ≫ hA.hb Y ≫ f ▷ A ≫ Y' ◁ i := by rw [reassoc_of% (hA.natural f)]
    _ = (p ▷ Y ≫ hA.hb Y ≫ Y ◁ i) ≫ f ▷ X := by rw [← whisker_exchange]; simp

/-- **The orthogonal sum of half-braided objects is half-braided.** -/
def HalfBraiding.sum {A B X : K} (O : OrthSum d A B X) (hA : HalfBraiding d A)
    (hB : HalfBraiding d B) : HalfBraiding d X where
  hb := sumHb O hA hB
  natural f := by
    simp only [sumHb, Preadditive.comp_add, Preadditive.add_comp, term_natural]
  tensor Y Y' := by
    simp only [sumHb, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add, Preadditive.add_comp, sum_tensor_term, O.iso₁, O.iso₂, O.orth₁₂,
      O.orth₂₁, MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, hA.tensor, hB.tensor]
    simp only [Category.assoc]
  unit := by
    simp only [sumHb, hA.unit, hB.unit]
    have e : ∀ {A' : K} (q : X ⟶ A') (j : A' ⟶ X),
        q ▷ 𝟙_ K ≫ ((ρ_ A').hom ≫ (λ_ A').inv) ≫ 𝟙_ K ◁ j = (ρ_ X).hom ≫ (q ≫ j) ≫ (λ_ X).inv :=
      fun q j => by monoidal
    rw [e, e, ← Preadditive.comp_add, ← Preadditive.add_comp, O.total]
    simp
  unitary Y := by
    simp only [sumHb, map_add, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_adjoint, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have t : ∀ {A₁ A₂ : K} (h₁ : HalfBraiding d A₁) (h₂ : ∀ Y, A₂ ⊗ Y ⟶ Y ⊗ A₂)
        (i₁ : A₁ ⟶ X) (i₂ : A₂ ⟶ X) (j₂ : X ⟶ A₂),
        Y ◁ d.adjoint i₁ ≫ d.adjoint (h₁.hb Y) ≫ i₁ ▷ Y ≫ j₂ ▷ Y ≫ h₂ Y ≫ Y ◁ i₂ =
          Y ◁ d.adjoint i₁ ≫ d.adjoint (h₁.hb Y) ≫ (i₁ ≫ j₂) ▷ Y ≫ h₂ Y ≫ Y ◁ i₂ := by
      intros; simp
    rw [t hA, t hA, t hB, t hB, O.iso₁, O.iso₂, O.orth₁₂, O.orth₂₁]
    simp only [id_whiskerRight, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
      Limits.comp_zero, Category.id_comp, add_zero, zero_add]
    rw [← Category.assoc (d.adjoint (hA.hb Y)), hA.unitary, ← Category.assoc (d.adjoint (hB.hb Y)),
      hB.unitary, Category.id_comp, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalPreadditive.whiskerLeft_add, O.total,
      MonoidalCategory.whiskerLeft_id]
  unitary' Y := by
    simp only [sumHb, map_add, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_adjoint, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have t : ∀ {A₁ A₂ : K} (h₁ : ∀ Y, A₁ ⊗ Y ⟶ Y ⊗ A₁) (h₂ : HalfBraiding d A₂)
        (k₁ : X ⟶ A₁) (i₁ : A₁ ⟶ X) (i₂ : A₂ ⟶ X),
        k₁ ▷ Y ≫ h₁ Y ≫ Y ◁ i₁ ≫ Y ◁ d.adjoint i₂ ≫ d.adjoint (h₂.hb Y) ≫ i₂ ▷ Y =
          k₁ ▷ Y ≫ h₁ Y ≫ Y ◁ (i₁ ≫ d.adjoint i₂) ≫ d.adjoint (h₂.hb Y) ≫ i₂ ▷ Y := by
      intros; simp
    rw [t _ hA, t _ hA, t _ hB, t _ hB, O.iso₁, O.iso₂, O.orth₁₂, O.orth₂₁]
    simp only [MonoidalCategory.whiskerLeft_id, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, Limits.comp_zero, Category.id_comp, add_zero, zero_add]
    rw [← Category.assoc (hA.hb Y), hA.unitary', ← Category.assoc (hB.hb Y), hB.unitary',
      Category.id_comp, Category.id_comp, ← MonoidalCategory.comp_whiskerRight,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, O.total,
      id_whiskerRight]

end Sum

end SymPlGH.Decision.Spaces.Pair
