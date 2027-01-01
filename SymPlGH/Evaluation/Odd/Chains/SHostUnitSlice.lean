module

public import SymPlGH.Evaluation.Odd.Chains.SHostSquares

/-!
# The product of a host on the slice of the unit of its second factor (Section 15)

Section 15 (the host `Z = D ⊗ A` with the product `(μ_D ⊗ μ_A)(1 ⊗ u ⊗ 1)` and the unit
`η ⊗ η`).

Insert the unit of `A` beside `D` (`unitSlice`). In any monoidal category:

* `hostProd_unit_left`: the product `hostProd` has the unit `hostUnit` on the left when it does so read through an
  isomorphism `φ : D ⊗ A ≅ Z`;
* `hostTwist_unit`: the left unit law of the host and the unit laws of `D` (left) and `A` (right) make the twist `U`
  carry `η_A ⊗ d` to `d ⊗ η_A`;
* `unitSlice_hostProd`: when the twist `U` passes the unit of `A` and `η_A η_A = τ η_A`, the product of the host on
  two slices is `τ` times the slice of the product of `D`;
* `unitSlice_conj_mul`: **the slice of the unit, read through `φ`, carries the product of `D` to the product of
  `Z`**, when the product and unit of `Z` read through `φ` as `hostProd` and `hostUnit` and the three unit laws
  hold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D A : C}

/-- The slice `d ↦ d ⊗ η_A` of the unit of `A` beside `D`. -/
def unitSlice (uA : 𝟙_ C ⟶ A) : D ⟶ D ⊗ A := (ρ_ D).inv ≫ (D ◁ uA)

variable (mD : D ⊗ D ⟶ D) (uD : 𝟙_ C ⟶ D) (mA : A ⊗ A ⟶ A) (uA : 𝟙_ C ⟶ A) (U : A ⊗ D ⟶ D ⊗ A)

/-- **The left unit law of the host from that of its reading through an isomorphism.** -/
theorem hostProd_unit_left {Z : C} (φ : D ⊗ A ≅ Z) (mZ : Z ⊗ Z ⟶ Z) (uZ : 𝟙_ C ⟶ Z)
    (hZmul : mZ = (φ.inv ▷ Z) ≫ ((D ⊗ A) ◁ φ.inv) ≫ hostProd mD mA U ≫ φ.hom)
    (hZunit : uZ = hostUnit uD uA ≫ φ.hom)
    (hZu : (λ_ Z).inv ≫ (uZ ▷ Z) ≫ mZ = 𝟙 Z) :
    (λ_ (D ⊗ A)).inv ≫ (hostUnit uD uA ▷ (D ⊗ A)) ≫ hostProd mD mA U = 𝟙 (D ⊗ A) := by
  have key : (λ_ Z).inv ≫ (hostUnit uD uA ▷ Z) ≫ ((D ⊗ A) ◁ φ.inv) ≫ hostProd mD mA U ≫ φ.hom = 𝟙 Z := by
    rw [← hZu, hZmul, hZunit, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc φ.hom φ.inv, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have ex : (𝟙_ C ◁ φ.hom) ≫ (hostUnit uD uA ▷ Z) = (hostUnit uD uA ▷ (D ⊗ A)) ≫ ((D ⊗ A) ◁ φ.hom) :=
    MonoidalCategory.whisker_exchange _ _
  calc (λ_ (D ⊗ A)).inv ≫ (hostUnit uD uA ▷ (D ⊗ A)) ≫ hostProd mD mA U
      = φ.hom ≫ ((λ_ Z).inv ≫ (hostUnit uD uA ▷ Z) ≫ ((D ⊗ A) ◁ φ.inv) ≫ hostProd mD mA U ≫ φ.hom) ≫
          φ.inv := by
        simp only [Category.assoc]
        rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, reassoc_of% ex,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
    _ = 𝟙 (D ⊗ A) := by rw [key, Category.id_comp, Iso.hom_inv_id]

/-- **The twist of the host passes the unit of `A`**: from the left unit law of the host and the unit laws of `D`
on the left and of `A` on the right. -/
theorem hostTwist_unit
    (hH : (λ_ (D ⊗ A)).inv ≫ (hostUnit uD uA ▷ (D ⊗ A)) ≫ hostProd mD mA U = 𝟙 (D ⊗ A))
    (hDu : (λ_ D).inv ≫ (uD ▷ D) ≫ mD = 𝟙 D) (hAu : (ρ_ A).inv ≫ (A ◁ uA) ≫ mA = 𝟙 A) :
    (λ_ D).inv ≫ (uA ▷ D) ≫ U = (ρ_ D).inv ≫ (D ◁ uA) := by
  set X : D ⟶ D ⊗ A := (λ_ D).inv ≫ (uA ▷ D) ≫ U with hX
  -- the unit of `A` on the right of `X`, then the product of `A`
  have hY : (ρ_ D).inv ≫ (D ◁ uA) ≫ (X ▷ A) ≫ (α_ D A A).hom ≫ (D ◁ mA) = X := by
    have ex : (D ◁ uA) ≫ (X ▷ A) = (X ▷ 𝟙_ C) ≫ ((D ⊗ A) ◁ uA) :=
      MonoidalCategory.whisker_exchange _ _
    rw [reassoc_of% ex, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
    have e2 : (ρ_ (D ⊗ A)).inv ≫ ((D ⊗ A) ◁ uA) ≫ (α_ D A A).hom ≫ (D ◁ mA) =
        D ◁ ((ρ_ A).inv ≫ (A ◁ uA) ≫ mA) := by monoidal
    rw [e2, hAu, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  -- the unit of `D` on the left of `X`, then the product of `D`
  have hL : (λ_ D).inv ≫ (uD ▷ D) ≫ (D ◁ X) ≫ (α_ D D A).inv ≫ (mD ▷ A) = X := by
    have ex : (uD ▷ D) ≫ (D ◁ X) = (𝟙_ C ◁ X) ≫ (uD ▷ (D ⊗ A)) :=
      (MonoidalCategory.whisker_exchange _ _).symm
    rw [reassoc_of% ex, ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    have e2 : (λ_ (D ⊗ A)).inv ≫ (uD ▷ (D ⊗ A)) ≫ (α_ D D A).inv ≫ (mD ▷ A) =
        ((λ_ D).inv ≫ (uD ▷ D) ≫ mD) ▷ A := by monoidal
    rw [e2, hDu, MonoidalCategory.id_whiskerRight, Category.comp_id]
  -- the host unit law on the slice
  have hS : unitSlice uA ≫ (λ_ (D ⊗ A)).inv ≫ (hostUnit uD uA ▷ (D ⊗ A)) ≫ hostProd mD mA U =
      unitSlice uA := by rw [hH, Category.comp_id]
  have ex0 : (D ◁ uA) ≫ (λ_ (D ⊗ A)).inv ≫ (uD ▷ (D ⊗ A)) =
      (λ_ (D ⊗ 𝟙_ C)).inv ≫ (uD ▷ (D ⊗ 𝟙_ C)) ≫ (D ◁ (D ◁ uA)) := by
    rw [MonoidalCategory.leftUnitor_inv_naturality_assoc, MonoidalCategory.whisker_exchange]
  have e1 : unitSlice uA ≫ (λ_ (D ⊗ A)).inv ≫ (hostUnit uD uA ▷ (D ⊗ A)) ≫ hostProd mD mA U =
      (ρ_ D).inv ≫ ((D ◁ uA) ≫ (λ_ (D ⊗ A)).inv ≫ (uD ▷ (D ⊗ A))) ≫
        (D ◁ ((λ_ (D ⊗ A)).inv ≫ (uA ▷ (D ⊗ A)))) ≫ (D ◁ (α_ A D A).inv) ≫ (D ◁ (U ▷ A)) ≫
        (D ◁ (α_ D A A).hom) ≫ (α_ D D (A ⊗ A)).inv ≫ ((D ⊗ D) ◁ mA) ≫ (mD ▷ A) := by
    unfold unitSlice hostUnit hostProd
    monoidal
  have e3 : (ρ_ D).inv ≫ ((λ_ (D ⊗ 𝟙_ C)).inv ≫ (uD ▷ (D ⊗ 𝟙_ C)) ≫ (D ◁ (D ◁ uA))) ≫
        (D ◁ ((λ_ (D ⊗ A)).inv ≫ (uA ▷ (D ⊗ A)))) ≫ (D ◁ (α_ A D A).inv) ≫ (D ◁ (U ▷ A)) ≫
        (D ◁ (α_ D A A).hom) ≫ (α_ D D (A ⊗ A)).inv ≫ ((D ⊗ D) ◁ mA) ≫ (mD ▷ A) =
      (λ_ D).inv ≫ (uD ▷ D) ≫
        (D ◁ ((ρ_ D).inv ≫ (D ◁ uA) ≫ (X ▷ A) ≫ (α_ D A A).hom ≫ (D ◁ mA))) ≫
        (α_ D D A).inv ≫ (mD ▷ A) := by
    rw [hX]
    monoidal
  rw [e1, ex0, e3, hY, hL] at hS
  exact hS

/-- **The product of the host on two slices of the unit of `A`** (Section 15): `τ` times the slice of the
product of `D`, when `u (η_A ⊗ d) = d ⊗ η_A` and `η_A η_A = τ η_A`. -/
theorem unitSlice_hostProd [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (τ : ℂ)
    (hU : (λ_ D).inv ≫ (uA ▷ D) ≫ U = (ρ_ D).inv ≫ (D ◁ uA))
    (hA : (λ_ (𝟙_ C)).inv ≫ (uA ▷ 𝟙_ C) ≫ (A ◁ uA) ≫ mA = τ • uA) :
    (unitSlice uA ⊗ₘ unitSlice uA) ≫ hostProd mD mA U = τ • (mD ≫ unitSlice uA) := by
  have e1 : (unitSlice uA ⊗ₘ unitSlice uA) ≫ hostProd mD mA U =
      (D ◁ ((λ_ D).inv ≫ (uA ▷ D) ≫ (ρ_ (A ⊗ D)).inv ≫ ((A ⊗ D) ◁ uA) ≫ (U ▷ A))) ≫
        (D ◁ (α_ D A A).hom) ≫ (α_ D D (A ⊗ A)).inv ≫ ((D ⊗ D) ◁ mA) ≫ (mD ▷ A) := by
    unfold unitSlice hostProd
    rw [MonoidalCategory.tensorHom_def]
    monoidal
  have e2 : (λ_ D).inv ≫ (uA ▷ D) ≫ (ρ_ (A ⊗ D)).inv ≫ ((A ⊗ D) ◁ uA) ≫ (U ▷ A) =
      (ρ_ D).inv ≫ (D ◁ uA) ≫ (ρ_ (D ⊗ A)).inv ≫ ((D ⊗ A) ◁ uA) := by
    rw [MonoidalCategory.whisker_exchange, ← MonoidalCategory.rightUnitor_inv_naturality_assoc, reassoc_of% hU]
  have e3 : (D ◁ ((ρ_ D).inv ≫ (D ◁ uA) ≫ (ρ_ (D ⊗ A)).inv ≫ ((D ⊗ A) ◁ uA))) ≫
        (D ◁ (α_ D A A).hom) ≫ (α_ D D (A ⊗ A)).inv ≫ ((D ⊗ D) ◁ mA) ≫ (mD ▷ A) =
      (ρ_ (D ⊗ D)).inv ≫ ((D ⊗ D) ◁ ((λ_ (𝟙_ C)).inv ≫ (uA ▷ 𝟙_ C) ≫ (A ◁ uA) ≫ mA)) ≫ (mD ▷ A) := by
    monoidal
  have ex : ((D ⊗ D) ◁ uA) ≫ (mD ▷ A) = (mD ▷ 𝟙_ C) ≫ (D ◁ uA) :=
    MonoidalCategory.whisker_exchange _ _
  rw [e1, e2, e3, hA, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, ex,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
  unfold unitSlice
  rfl

/-- **The slice of the unit of `A` read through `φ` carries the product of `D` to the product of `Z`**
(Section 15), for a multiple `u_B = c η_A` of the unit of `A`: `ζ(a ⊗ u_B) ζ(a' ⊗ u_B) = c ζ(a a' ⊗ u_B)`, when
the product and unit of `Z` read through `φ` as `hostProd` and `hostUnit` and the left unit law of `Z`, the left
unit law of `D` and the right unit law of `A` hold. -/
theorem unitSlice_conj_mul [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {Z : C}
    (φ : D ⊗ A ≅ Z) (mZ : Z ⊗ Z ⟶ Z) (uZ : 𝟙_ C ⟶ Z)
    (hZmul : mZ = (φ.inv ▷ Z) ≫ ((D ⊗ A) ◁ φ.inv) ≫ hostProd mD mA U ≫ φ.hom)
    (hZunit : uZ = hostUnit uD uA ≫ φ.hom)
    (hZu : (λ_ Z).inv ≫ (uZ ▷ Z) ≫ mZ = 𝟙 Z)
    (hDu : (λ_ D).inv ≫ (uD ▷ D) ≫ mD = 𝟙 D) (hAu : (ρ_ A).inv ≫ (A ◁ uA) ≫ mA = 𝟙 A)
    (c : ℂ) (uB : 𝟙_ C ⟶ A) (hB : uB = c • uA) :
    (((ρ_ D).inv ≫ (D ◁ uB) ≫ φ.hom) ⊗ₘ ((ρ_ D).inv ≫ (D ◁ uB) ≫ φ.hom)) ≫ mZ =
      c • (mD ≫ (ρ_ D).inv ≫ (D ◁ uB) ≫ φ.hom) := by
  have hH := hostProd_unit_left mD uD mA uA U φ mZ uZ hZmul hZunit hZu
  have hU := hostTwist_unit mD uD mA uA U hH hDu hAu
  have hA : (λ_ (𝟙_ C)).inv ≫ (uA ▷ 𝟙_ C) ≫ (A ◁ uA) ≫ mA = (1 : ℂ) • uA := by
    rw [one_smul, MonoidalCategory.unitors_inv_equal, ← MonoidalCategory.rightUnitor_inv_naturality_assoc,
      hAu, Category.comp_id]
  have hS := unitSlice_hostProd mD mA uA U 1 hU hA
  rw [one_smul] at hS
  have hφ : (φ.hom ⊗ₘ φ.hom) ≫ (φ.inv ▷ Z) ≫ ((D ⊗ A) ◁ φ.inv) = 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id]
  have h1 : ((unitSlice uA ≫ φ.hom) ⊗ₘ (unitSlice uA ≫ φ.hom)) ≫ mZ = mD ≫ unitSlice uA ≫ φ.hom := by
    rw [hZmul, ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, reassoc_of% hφ, reassoc_of% hS]
  have hs : (ρ_ D).inv ≫ (D ◁ uB) ≫ φ.hom = c • (unitSlice uA ≫ φ.hom) := by
    rw [hB, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    unfold unitSlice
    rw [Category.assoc]
  have t : ∀ x : D ⟶ Z, (c • x) ⊗ₘ (c • x) = (c * c) • (x ⊗ₘ x) := fun x => by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, ← MonoidalCategory.tensorHom_def]
  rw [hs, t, Linear.smul_comp, h1, Linear.comp_smul, smul_smul]

end SymPlGH.Evaluation.Odd.Chains
