module

public import SymPlGH.Evaluation.Odd.Chains.BimCategory
public import Mathlib.CategoryTheory.Monoidal.Category

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps carried along equalities of objects

Two maps `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂` **agree along** equalities `X₁ = X₂`, `Y₁ = Y₂` when
`f₁ = eqToHom ≫ f₂ ≫ eqToHom` (`HomTr`). Agreement passes to composites, products, whiskerings, the structural
isomorphisms and, for bimodules, adjoints, so that maps built in the same way from agreeing pieces agree.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section Cat

variable {C : Type*} [Category C]

/-- **Two maps agree along equalities of their sources and targets.** -/
def HomTr {X₁ Y₁ X₂ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) : Prop :=
  f₁ = eqToHom hX ≫ f₂ ≫ eqToHom hY.symm

namespace HomTr

/-- Maps agreeing along reflexive equalities are equal. -/
theorem eq {X Y : C} {f₁ f₂ : X ⟶ Y} (h : HomTr rfl rfl f₁ f₂) : f₁ = f₂ := by
  simpa [HomTr] using h

/-- Every map agrees with itself along reflexive equalities. -/
theorem refl {X Y : C} (f : X ⟶ Y) : HomTr rfl rfl f f := by simp [HomTr]

/-- Identities agree along any equality of objects. -/
theorem id {X₁ X₂ : C} (hX : X₁ = X₂) : HomTr hX hX (𝟙 X₁) (𝟙 X₂) := by
  subst hX
  simp [HomTr]

/-- Heterogeneously equal maps agree along the equalities of their endpoints. -/
theorem of_heq {X₁ Y₁ X₂ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂) {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (h : HEq f₁ f₂) : HomTr hX hY f₁ f₂ := by
  subst hX hY
  simp [HomTr, eq_of_heq h]

/-- Agreement along equalities is preserved by composition. -/
theorem comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} {hX : X₁ = X₂} {hY : Y₁ = Y₂} {hZ : Z₁ = Z₂} {f₁ : X₁ ⟶ Y₁}
    {f₂ : X₂ ⟶ Y₂} {g₁ : Y₁ ⟶ Z₁} {g₂ : Y₂ ⟶ Z₂} (hf : HomTr hX hY f₁ f₂) (hg : HomTr hY hZ g₁ g₂) :
    HomTr hX hZ (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  subst hX hY hZ
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  rw [hf, hg]

end HomTr

end Cat

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

namespace HomTr

/-- Agreement along equalities is preserved by tensor products. -/
theorem tensor {X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : C} {hX : X₁ = X₂} {hY : Y₁ = Y₂} {hX' : X₁' = X₂'}
    {hY' : Y₁' = Y₂'} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : X₁' ⟶ Y₁'} {g₂ : X₂' ⟶ Y₂'} (hf : HomTr hX hY f₁ f₂)
    (hg : HomTr hX' hY' g₁ g₂) :
    HomTr (congrArg₂ (· ⊗ ·) hX hX') (congrArg₂ (· ⊗ ·) hY hY') (f₁ ⊗ₘ g₁) (f₂ ⊗ₘ g₂) := by
  subst hX hY hX' hY'
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  rw [hf, hg]

/-- Agreement along equalities is preserved by left whiskering. -/
theorem whiskerLeft {Z₁ Z₂ X₁ Y₁ X₂ Y₂ : C} (hZ : Z₁ = Z₂) {hX : X₁ = X₂} {hY : Y₁ = Y₂} {f₁ : X₁ ⟶ Y₁}
    {f₂ : X₂ ⟶ Y₂} (hf : HomTr hX hY f₁ f₂) :
    HomTr (congrArg₂ (· ⊗ ·) hZ hX) (congrArg₂ (· ⊗ ·) hZ hY) (Z₁ ◁ f₁) (Z₂ ◁ f₂) := by
  subst hZ hX hY
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  rw [hf]

/-- Agreement along equalities is preserved by right whiskering. -/
theorem whiskerRight {Z₁ Z₂ X₁ Y₁ X₂ Y₂ : C} (hZ : Z₁ = Z₂) {hX : X₁ = X₂} {hY : Y₁ = Y₂} {f₁ : X₁ ⟶ Y₁}
    {f₂ : X₂ ⟶ Y₂} (hf : HomTr hX hY f₁ f₂) :
    HomTr (congrArg₂ (· ⊗ ·) hX hZ) (congrArg₂ (· ⊗ ·) hY hZ) (f₁ ▷ Z₁) (f₂ ▷ Z₂) := by
  subst hZ hX hY
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  rw [hf]

/-- Associators agree along equalities of the three factors. -/
theorem associator_hom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) :
    HomTr (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hX hY) hZ) (congrArg₂ (· ⊗ ·) hX (congrArg₂ (· ⊗ ·) hY hZ))
      (α_ X₁ Y₁ Z₁).hom (α_ X₂ Y₂ Z₂).hom := by
  subst hX hY hZ
  simp [HomTr]

/-- Inverse associators agree along equalities of the three factors. -/
theorem associator_inv {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) :
    HomTr (congrArg₂ (· ⊗ ·) hX (congrArg₂ (· ⊗ ·) hY hZ)) (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) hX hY) hZ)
      (α_ X₁ Y₁ Z₁).inv (α_ X₂ Y₂ Z₂).inv := by
  subst hX hY hZ
  simp [HomTr]

/-- Left unitors agree along an equality of objects. -/
theorem leftUnitor_hom {X₁ X₂ : C} (hX : X₁ = X₂) :
    HomTr (congrArg₂ (· ⊗ ·) (rfl : 𝟙_ C = 𝟙_ C) hX) hX (λ_ X₁).hom (λ_ X₂).hom := by
  subst hX
  simp [HomTr]

/-- Right unitors agree along an equality of objects. -/
theorem rightUnitor_hom {X₁ X₂ : C} (hX : X₁ = X₂) :
    HomTr (congrArg₂ (· ⊗ ·) hX (rfl : 𝟙_ C = 𝟙_ C)) hX (ρ_ X₁).hom (ρ_ X₂).hom := by
  subst hX
  simp [HomTr]

/-- Inverse left unitors agree along an equality of objects. -/
theorem leftUnitor_inv {X₁ X₂ : C} (hX : X₁ = X₂) :
    HomTr hX (congrArg₂ (· ⊗ ·) (rfl : 𝟙_ C = 𝟙_ C) hX) (λ_ X₁).inv (λ_ X₂).inv := by
  subst hX
  simp [HomTr]

/-- Inverse right unitors agree along an equality of objects. -/
theorem rightUnitor_inv {X₁ X₂ : C} (hX : X₁ = X₂) :
    HomTr hX (congrArg₂ (· ⊗ ·) hX (rfl : 𝟙_ C = 𝟙_ C)) (ρ_ X₁).inv (ρ_ X₂).inv := by
  subst hX
  simp [HomTr]

end HomTr

end Monoidal

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- Agreement along equalities of bimodules is preserved by adjoints. -/
theorem HomTr.adj {X₁ Y₁ X₂ Y₂ : BimCat F} {hX : X₁ = X₂} {hY : Y₁ = Y₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (hf : HomTr hX hY f₁ f₂) : HomTr hY hX (BimCat.adj f₁) (BimCat.adj f₂) := by
  subst hX hY
  unfold HomTr at *
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  rw [hf]

end Bim

end SymPlGH.Evaluation.Odd.Chains
