module

public import SymPlGH.Evaluation.Odd.Chains.HostInverse
public import SymPlGH.Evaluation.Odd.Chains.DescendedAlgebra

/-!
# The squares of the S-host passage from its two strands (Section 15)

Section 15: the passage `c^S := (I ⊗ S)(R_L ⊗ I)` of `D_L` through `Z_R` is natural for the product,
unit and adjoints of `Z_R`, with both unit flips. Composition reads, in the chart `G_L`, as `a^(1/2) m` with
`m := (μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)` and unit `η ⊗ η`. The product naturality of `c^S`, after `R_L` and `S`
are moved past `μ_(D_L)` and `μ_(A_R)` by their COPY naturality, reduces to
`(I ⊗ S)(R_L ⊗ I)(I ⊗ T^*) = (T^* ⊗ I)(I ⊗ R_L)(S ⊗ I)`; the unit flips of `c^S` come from those of `R_L` and `S`.

In any monoidal category, for objects `D`, `A` with products and units, a passage `R` of `D` through
`D`, a passage `S` of `D` through `A` and a passage `U = T^*` of `A` through `D`:

* `hostProd`, `hostUnit`: the product `(μ_D ⊗ μ_A)(I ⊗ U ⊗ I)` and the unit `η ⊗ η` on `D ⊗ A`;
* `hostPass`: the cabled passage `(I ⊗ S)(R ⊗ I)` of `D` through `D ⊗ A`;
* `hostPass_mulNatural`, `hostPass_unitFlip`: if `R` and `S` are natural for the product and the unit
  of their passing strand `D`, so is `hostPass`;
* `hostPass_throughMul`: if `R` and `S` are natural for the products of the strands they pass and
  the braid `(I ⊗ S)(R ⊗ I)(I ⊗ U) = (U ⊗ I)(I ⊗ R)(S ⊗ I)` holds, `hostPass` is natural for
  `hostProd`;
* `hostPass_throughUnit`: the unit flips of `R` and `S` on the strands they pass give the unit square
  of `hostPass` for `hostUnit`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D A : C}

/-- The product `(μ_D ⊗ μ_A)(I ⊗ U ⊗ I)` on `D ⊗ A`. -/
def hostProd (mD : D ⊗ D ⟶ D) (mA : A ⊗ A ⟶ A) (U : A ⊗ D ⟶ D ⊗ A) :
    (D ⊗ A) ⊗ (D ⊗ A) ⟶ D ⊗ A :=
  (α_ D A (D ⊗ A)).hom ≫ (D ◁ (α_ A D A).inv) ≫ (D ◁ (U ▷ A)) ≫ (D ◁ (α_ D A A).hom) ≫
    (α_ D D (A ⊗ A)).inv ≫ ((D ⊗ D) ◁ mA) ≫ (mD ▷ A)

/-- The unit `η ⊗ η` on `D ⊗ A`. -/
def hostUnit (uD : 𝟙_ C ⟶ D) (uA : 𝟙_ C ⟶ A) : 𝟙_ C ⟶ D ⊗ A :=
  (λ_ (𝟙_ C)).inv ≫ (uD ▷ 𝟙_ C) ≫ (D ◁ uA)

/-- The cabled passage `(I ⊗ S)(R ⊗ I)` of `D` through `D ⊗ A`. -/
def hostPass (R : D ⊗ D ⟶ D ⊗ D) (S : D ⊗ A ⟶ A ⊗ D) : D ⊗ (D ⊗ A) ⟶ (D ⊗ A) ⊗ D :=
  (α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv

variable (mD : D ⊗ D ⟶ D) (uD : 𝟙_ C ⟶ D) (mA : A ⊗ A ⟶ A) (uA : 𝟙_ C ⟶ A)
  (R : D ⊗ D ⟶ D ⊗ D) (S : D ⊗ A ⟶ A ⊗ D) (U : A ⊗ D ⟶ D ⊗ A)

/-- **The cabled passage is natural for the product of its passing strand.** -/
theorem hostPass_mulNatural
    (hR : (mD ▷ D) ≫ R = (α_ D D D).hom ≫ (D ◁ R) ≫ (α_ D D D).inv ≫ (R ▷ D) ≫
      (α_ D D D).hom ≫ (D ◁ mD))
    (hS : (mD ▷ A) ≫ S = (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv ≫ (S ▷ D) ≫
      (α_ A D D).hom ≫ (A ◁ mD)) :
    (mD ▷ (D ⊗ A)) ≫ hostPass R S = (α_ D D (D ⊗ A)).hom ≫ (D ◁ hostPass R S) ≫
      (α_ D (D ⊗ A) D).inv ≫ (hostPass R S ▷ D) ≫ (α_ (D ⊗ A) D D).hom ≫ ((D ⊗ A) ◁ mD) := by
  have ex : (R ▷ (D ⊗ A)) ≫ ((D ⊗ D) ◁ S) = ((D ⊗ D) ◁ S) ≫ (R ▷ (A ⊗ D)) :=
    (MonoidalCategory.whisker_exchange R S).symm
  calc (mD ▷ (D ⊗ A)) ≫ hostPass R S
      = (α_ (D ⊗ D) D A).inv ≫ (((mD ▷ D) ≫ R) ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫
          (α_ D A D).inv := by unfold hostPass; monoidal
    _ = (α_ (D ⊗ D) D A).inv ≫ (((α_ D D D).hom ≫ (D ◁ R) ≫ (α_ D D D).inv) ▷ A) ≫
          (α_ (D ⊗ D) D A).hom ≫ (R ▷ (D ⊗ A)) ≫ (α_ (D ⊗ D) D A).inv ≫
          ((α_ D D D).hom ▷ A) ≫ (α_ D (D ⊗ D) A).hom ≫
          (D ◁ ((mD ▷ A) ≫ S)) ≫ (α_ D A D).inv := by rw [hR]; monoidal
    _ = (α_ (D ⊗ D) D A).inv ≫ (((α_ D D D).hom ≫ (D ◁ R) ≫ (α_ D D D).inv) ▷ A) ≫
          (α_ (D ⊗ D) D A).hom ≫ ((R ▷ (D ⊗ A)) ≫ ((D ⊗ D) ◁ S)) ≫ (α_ D D (A ⊗ D)).hom ≫
          (D ◁ ((α_ D A D).inv ≫ (S ▷ D) ≫ (α_ A D D).hom ≫ (A ◁ mD))) ≫
          (α_ D A D).inv := by rw [hS]; monoidal
    _ = (α_ (D ⊗ D) D A).inv ≫ (((α_ D D D).hom ≫ (D ◁ R) ≫ (α_ D D D).inv) ▷ A) ≫
          (α_ (D ⊗ D) D A).hom ≫ (((D ⊗ D) ◁ S) ≫ (R ▷ (A ⊗ D))) ≫ (α_ D D (A ⊗ D)).hom ≫
          (D ◁ ((α_ D A D).inv ≫ (S ▷ D) ≫ (α_ A D D).hom ≫ (A ◁ mD))) ≫
          (α_ D A D).inv := by rw [ex]
    _ = _ := by unfold hostPass; monoidal

/-- **The cabled passage has the unit flip of its passing strand.** -/
theorem hostPass_unitFlip (hR : (λ_ D).inv ≫ (uD ▷ D) ≫ R = (ρ_ D).inv ≫ (D ◁ uD))
    (hS : (λ_ A).inv ≫ (uD ▷ A) ≫ S = (ρ_ A).inv ≫ (A ◁ uD)) :
    (λ_ (D ⊗ A)).inv ≫ (uD ▷ (D ⊗ A)) ≫ hostPass R S = (ρ_ (D ⊗ A)).inv ≫ ((D ⊗ A) ◁ uD) := by
  calc (λ_ (D ⊗ A)).inv ≫ (uD ▷ (D ⊗ A)) ≫ hostPass R S
      = (((λ_ D).inv ≫ (uD ▷ D) ≫ R) ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv := by
        unfold hostPass; monoidal
    _ = (D ◁ ((λ_ A).inv ≫ (uD ▷ A) ≫ S)) ≫ (α_ D A D).inv := by rw [hR]; monoidal
    _ = _ := by rw [hS]; monoidal

/-- **The unit square of the cabled passage for the unit `η ⊗ η` of `D ⊗ A`.** -/
theorem hostPass_throughUnit (hR : (ρ_ D).inv ≫ (D ◁ uD) ≫ R = (λ_ D).inv ≫ (uD ▷ D))
    (hS : (ρ_ D).inv ≫ (D ◁ uA) ≫ S = (λ_ D).inv ≫ (uA ▷ D)) :
    (ρ_ D).inv ≫ (D ◁ hostUnit uD uA) ≫ hostPass R S = (λ_ D).inv ≫ (hostUnit uD uA ▷ D) := by
  have ex : ((D ⊗ D) ◁ uA) ≫ (R ▷ A) = (R ▷ 𝟙_ C) ≫ ((D ⊗ D) ◁ uA) :=
    MonoidalCategory.whisker_exchange R uA
  calc (ρ_ D).inv ≫ (D ◁ hostUnit uD uA) ≫ hostPass R S
      = (ρ_ D).inv ≫ (D ◁ uD) ≫ (ρ_ (D ⊗ D)).inv ≫ (((D ⊗ D) ◁ uA) ≫ (R ▷ A)) ≫
          (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv := by unfold hostPass hostUnit; monoidal
    _ = ((ρ_ D).inv ≫ (D ◁ uD) ≫ R) ≫ (ρ_ (D ⊗ D)).inv ≫ ((D ⊗ D) ◁ uA) ≫
          (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv := by rw [ex]; monoidal
    _ = (λ_ D).inv ≫ (uD ▷ D) ≫ (D ◁ ((ρ_ D).inv ≫ (D ◁ uA) ≫ S)) ≫ (α_ D A D).inv := by
        rw [hR]; monoidal
    _ = _ := by rw [hS]; unfold hostUnit; monoidal

/-- **The cabled passage is natural for the product of `D ⊗ A`**, given the product squares of `R`
and `S` for the strands they pass and the braid `(I ⊗ S)(R ⊗ I)(I ⊗ U) = (U ⊗ I)(I ⊗ R)(S ⊗ I)`. -/
theorem hostPass_throughMul
    (hR : (D ◁ mD) ≫ R = (α_ D D D).inv ≫ (R ▷ D) ≫ (α_ D D D).hom ≫ (D ◁ R) ≫
      (α_ D D D).inv ≫ (mD ▷ D))
    (hS : (D ◁ mA) ≫ S = (α_ D A A).inv ≫ (S ▷ A) ≫ (α_ A D A).hom ≫ (A ◁ S) ≫
      (α_ A A D).inv ≫ (mA ▷ D))
    (hB : (D ◁ U) ≫ (α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S) =
      (α_ D A D).inv ≫ (S ▷ D) ≫ (α_ A D D).hom ≫ (A ◁ R) ≫ (α_ A D D).inv ≫ (U ▷ D) ≫
        (α_ D A D).hom) :
    (D ◁ hostProd mD mA U) ≫ hostPass R S =
      (α_ D (D ⊗ A) (D ⊗ A)).inv ≫ (hostPass R S ▷ (D ⊗ A)) ≫ (α_ (D ⊗ A) D (D ⊗ A)).hom ≫
        ((D ⊗ A) ◁ hostPass R S) ≫ (α_ (D ⊗ A) (D ⊗ A) D).inv ≫ (hostProd mD mA U ▷ D) := by
  set V : A ⊗ (D ⊗ A) ⟶ D ⊗ (A ⊗ A) := (α_ A D A).inv ≫ (U ▷ A) ≫ (α_ D A A).hom with hV
  set B : D ⊗ (A ⊗ A) ⟶ A ⊗ D := (α_ D A A).inv ≫ (S ▷ A) ≫ (α_ A D A).hom ≫ (A ◁ S) ≫
    (α_ A A D).inv ≫ (mA ▷ D) with hB'
  have ex1 : ((D ⊗ (D ⊗ D)) ◁ mA) ≫ (((D ◁ mD) ≫ R) ▷ A) =
      (((D ◁ mD) ≫ R) ▷ (A ⊗ A)) ≫ ((D ⊗ D) ◁ mA) :=
    MonoidalCategory.whisker_exchange _ _
  have ex2 : (mD ▷ (D ⊗ (A ⊗ A))) ≫ (D ◁ B) = ((D ⊗ D) ◁ B) ≫ (mD ▷ (A ⊗ D)) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have ex3 : ((D ⊗ D) ◁ V) ≫ (R ▷ (D ⊗ (A ⊗ A))) = (R ▷ (A ⊗ (D ⊗ A))) ≫ ((D ⊗ D) ◁ V) :=
    MonoidalCategory.whisker_exchange _ _
  have ex4 : (U ▷ (D ⊗ A)) ≫ ((D ⊗ A) ◁ S) = ((A ⊗ D) ◁ S) ≫ (U ▷ (A ⊗ D)) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  calc (D ◁ hostProd mD mA U) ≫ hostPass R S
      = (D ◁ (α_ D A (D ⊗ A)).hom) ≫ (D ◁ (D ◁ V)) ≫ (D ◁ (α_ D D (A ⊗ A)).inv) ≫
          (α_ D (D ⊗ D) (A ⊗ A)).inv ≫ (((D ⊗ (D ⊗ D)) ◁ mA) ≫ (((D ◁ mD) ≫ R) ▷ A)) ≫
          (α_ D D A).hom ≫ (D ◁ S) ≫ (α_ D A D).inv := by
        rw [hV]; unfold hostProd hostPass; monoidal
    _ = (D ◁ (α_ D A (D ⊗ A)).hom) ≫ (D ◁ (D ◁ V)) ≫ (D ◁ (α_ D D (A ⊗ A)).inv) ≫
          (α_ D (D ⊗ D) (A ⊗ A)).inv ≫ (((D ◁ mD) ≫ R) ▷ (A ⊗ A)) ≫
          (α_ D D (A ⊗ A)).hom ≫ (D ◁ ((D ◁ mA) ≫ S)) ≫ (α_ D A D).inv := by
        rw [ex1]; monoidal
    _ = (D ◁ (α_ D A (D ⊗ A)).hom) ≫ (D ◁ (D ◁ V)) ≫ (D ◁ (α_ D D (A ⊗ A)).inv) ≫
          (α_ D (D ⊗ D) (A ⊗ A)).inv ≫
          (((α_ D D D).inv ≫ (R ▷ D) ≫ (α_ D D D).hom ≫ (D ◁ R) ≫ (α_ D D D).inv) ▷ (A ⊗ A)) ≫
          (α_ (D ⊗ D) D (A ⊗ A)).hom ≫ ((mD ▷ (D ⊗ (A ⊗ A))) ≫ (D ◁ B)) ≫ (α_ D A D).inv := by
        rw [hR, hS, hB']; monoidal
    _ = (D ◁ (α_ D A (D ⊗ A)).hom) ≫ (α_ D D (A ⊗ (D ⊗ A))).inv ≫
          (((D ⊗ D) ◁ V) ≫ (R ▷ (D ⊗ (A ⊗ A)))) ≫
          (α_ D D (D ⊗ (A ⊗ A))).hom ≫ (D ◁ (α_ D D (A ⊗ A)).inv) ≫ (D ◁ (R ▷ (A ⊗ A))) ≫
          (D ◁ (α_ D D (A ⊗ A)).hom) ≫ (α_ D D (D ⊗ (A ⊗ A))).inv ≫ ((D ⊗ D) ◁ B) ≫
          (mD ▷ (A ⊗ D)) ≫ (α_ D A D).inv := by
        rw [ex2]; monoidal
    _ = (D ◁ (α_ D A (D ⊗ A)).hom) ≫ (α_ D D (A ⊗ (D ⊗ A))).inv ≫ (R ▷ (A ⊗ (D ⊗ A))) ≫
          (α_ D D (A ⊗ (D ⊗ A))).hom ≫ (D ◁ (D ◁ (α_ A D A).inv)) ≫
          (D ◁ (α_ D (A ⊗ D) A).inv) ≫
          (D ◁ (((D ◁ U) ≫ (α_ D D A).inv ≫ (R ▷ A) ≫ (α_ D D A).hom ≫ (D ◁ S)) ▷ A)) ≫
          (D ◁ (α_ D (A ⊗ D) A).hom) ≫ (D ◁ (D ◁ (α_ A D A).hom)) ≫
          (D ◁ (D ◁ (A ◁ S))) ≫ (D ◁ (D ◁ (α_ A A D).inv)) ≫ (D ◁ (D ◁ (mA ▷ D))) ≫
          (α_ D D (A ⊗ D)).inv ≫ (mD ▷ (A ⊗ D)) ≫ (α_ D A D).inv := by
        rw [ex3, hV, hB']; monoidal
    _ = (D ◁ (α_ D A (D ⊗ A)).hom) ≫ (α_ D D (A ⊗ (D ⊗ A))).inv ≫ (R ▷ (A ⊗ (D ⊗ A))) ≫
          (α_ D D (A ⊗ (D ⊗ A))).hom ≫ (D ◁ (D ◁ (α_ A D A).inv)) ≫
          (D ◁ (α_ D (A ⊗ D) A).inv) ≫
          (D ◁ (((α_ D A D).inv ≫ (S ▷ D) ≫ (α_ A D D).hom ≫ (A ◁ R)) ▷ A)) ≫
          (D ◁ ((α_ A D D).inv ▷ A)) ≫ (D ◁ (α_ (A ⊗ D) D A).hom) ≫
          (D ◁ ((U ▷ (D ⊗ A)) ≫ ((D ⊗ A) ◁ S))) ≫
          (D ◁ (α_ D A (A ⊗ D)).hom) ≫ (D ◁ (D ◁ (α_ A A D).inv)) ≫ (D ◁ (D ◁ (mA ▷ D))) ≫
          (α_ D D (A ⊗ D)).inv ≫ (mD ▷ (A ⊗ D)) ≫ (α_ D A D).inv := by
        rw [hB]; monoidal
    _ = _ := by rw [ex4]; unfold hostProd hostPass; monoidal

section Transport

variable {X Zo : C} (φ : X ≅ Zo) (Γ' : D ⊗ X ⟶ X ⊗ D)

/-- The passage `Γ'` of `D` through `X` read on `Zo` through an isomorphism `φ : X ≅ Zo`. -/
def conjPass : D ⊗ Zo ⟶ Zo ⊗ D := (D ◁ φ.inv) ≫ Γ' ≫ (φ.hom ▷ D)

/-- **Transport of the product square of the passing strand.** -/
theorem conjPass_mulNatural
    (h : (mD ▷ X) ≫ Γ' = (α_ D D X).hom ≫ (D ◁ Γ') ≫ (α_ D X D).inv ≫ (Γ' ▷ D) ≫
      (α_ X D D).hom ≫ (X ◁ mD)) :
    (mD ▷ Zo) ≫ conjPass φ Γ' = (α_ D D Zo).hom ≫ (D ◁ conjPass φ Γ') ≫ (α_ D Zo D).inv ≫
      (conjPass φ Γ' ▷ D) ≫ (α_ Zo D D).hom ≫ (Zo ◁ mD) := by
  have ex1 : (mD ▷ Zo) ≫ (D ◁ φ.inv) = ((D ⊗ D) ◁ φ.inv) ≫ (mD ▷ X) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have ex2 : (φ.hom ▷ (D ⊗ D)) ≫ (Zo ◁ mD) = (X ◁ mD) ≫ (φ.hom ▷ D) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  calc (mD ▷ Zo) ≫ conjPass φ Γ'
      = ((mD ▷ Zo) ≫ (D ◁ φ.inv)) ≫ Γ' ≫ (φ.hom ▷ D) := by unfold conjPass; simp only [Category.assoc]
    _ = ((D ⊗ D) ◁ φ.inv) ≫ ((mD ▷ X) ≫ Γ') ≫ (φ.hom ▷ D) := by rw [ex1]; simp only [Category.assoc]
    _ = ((D ⊗ D) ◁ φ.inv) ≫ (α_ D D X).hom ≫ (D ◁ Γ') ≫ (α_ D X D).inv ≫ (Γ' ▷ D) ≫
          (α_ X D D).hom ≫ ((X ◁ mD) ≫ (φ.hom ▷ D)) := by rw [h]; simp only [Category.assoc]
    _ = ((D ⊗ D) ◁ φ.inv) ≫ (α_ D D X).hom ≫ (D ◁ Γ') ≫ (α_ D X D).inv ≫ (Γ' ▷ D) ≫
          (α_ X D D).hom ≫ (φ.hom ▷ (D ⊗ D)) ≫ (Zo ◁ mD) := by rw [← ex2]
    _ = (α_ D D Zo).hom ≫ (D ◁ (D ◁ φ.inv)) ≫ (D ◁ Γ') ≫ (D ◁ ((φ.hom ≫ φ.inv) ▷ D)) ≫
          (α_ D X D).inv ≫ (Γ' ▷ D) ≫ ((φ.hom ▷ D) ▷ D) ≫ (α_ Zo D D).hom ≫ (Zo ◁ mD) := by
        rw [Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id]
        monoidal
    _ = _ := by unfold conjPass; monoidal

/-- **Transport of the unit flip of the passing strand.** -/
theorem conjPass_unitFlip (h : (λ_ X).inv ≫ (uD ▷ X) ≫ Γ' = (ρ_ X).inv ≫ (X ◁ uD)) :
    (λ_ Zo).inv ≫ (uD ▷ Zo) ≫ conjPass φ Γ' = (ρ_ Zo).inv ≫ (Zo ◁ uD) := by
  calc (λ_ Zo).inv ≫ (uD ▷ Zo) ≫ conjPass φ Γ'
      = φ.inv ≫ ((λ_ X).inv ≫ (uD ▷ X) ≫ Γ') ≫ (φ.hom ▷ D) := by
        unfold conjPass
        rw [← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
        simp only [Category.assoc]
    _ = _ := by
        rw [h, Category.assoc, MonoidalCategory.whisker_exchange,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The double passage through `Y ⊗ Y`. -/
def doublePass {Y : C} (Γ : D ⊗ Y ⟶ Y ⊗ D) : D ⊗ (Y ⊗ Y) ⟶ (Y ⊗ Y) ⊗ D :=
  (α_ D Y Y).inv ≫ (Γ ▷ Y) ≫ (α_ Y D Y).hom ≫ (Y ◁ Γ) ≫ (α_ Y Y D).inv

/-- The double passage of a conjugated passage is the conjugated double passage. -/
theorem doublePass_conj :
    doublePass (conjPass φ Γ') = (D ◁ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv))) ≫ doublePass Γ' ≫
      (((φ.hom ▷ X) ≫ (Zo ◁ φ.hom)) ▷ D) := by
  have ex1 : (φ.hom ▷ (D ⊗ Zo)) ≫ (Zo ◁ ((D ◁ φ.inv) ≫ Γ')) =
      (X ◁ ((D ◁ φ.inv) ≫ Γ')) ≫ (φ.hom ▷ (X ⊗ D)) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have ex2 : (Γ' ▷ Zo) ≫ ((X ⊗ D) ◁ φ.inv) = ((D ⊗ X) ◁ φ.inv) ≫ (Γ' ▷ X) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  calc doublePass (conjPass φ Γ')
      = (α_ D Zo Zo).inv ≫ (((D ◁ φ.inv) ≫ Γ') ▷ Zo) ≫ (α_ X D Zo).hom ≫
          ((φ.hom ▷ (D ⊗ Zo)) ≫ (Zo ◁ ((D ◁ φ.inv) ≫ Γ'))) ≫ (Zo ◁ (φ.hom ▷ D)) ≫
          (α_ Zo Zo D).inv := by unfold doublePass conjPass; monoidal
    _ = (α_ D Zo Zo).inv ≫ ((D ◁ φ.inv) ▷ Zo) ≫ ((Γ' ▷ Zo) ≫ ((X ⊗ D) ◁ φ.inv)) ≫
          (α_ X D X).hom ≫ (X ◁ Γ') ≫ (φ.hom ▷ (X ⊗ D)) ≫ (Zo ◁ (φ.hom ▷ D)) ≫
          (α_ Zo Zo D).inv := by rw [ex1]; monoidal
    _ = _ := by rw [ex2]; unfold doublePass; monoidal

/-- **Transport of the product square through the algebra**: for the product
`(φ⁻¹ ⊗ φ⁻¹) m φ` on `Zo`. -/
theorem conjPass_throughMul (mP : X ⊗ X ⟶ X)
    (h : (D ◁ mP) ≫ Γ' = (α_ D X X).inv ≫ (Γ' ▷ X) ≫ (α_ X D X).hom ≫ (X ◁ Γ') ≫
      (α_ X X D).inv ≫ (mP ▷ D)) :
    (D ◁ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv) ≫ mP ≫ φ.hom)) ≫ conjPass φ Γ' =
      (α_ D Zo Zo).inv ≫ (conjPass φ Γ' ▷ Zo) ≫ (α_ Zo D Zo).hom ≫ (Zo ◁ conjPass φ Γ') ≫
        (α_ Zo Zo D).inv ≫ (((φ.inv ▷ Zo) ≫ (X ◁ φ.inv) ≫ mP ≫ φ.hom) ▷ D) := by
  have hd : (D ◁ mP) ≫ Γ' = doublePass Γ' ≫ (mP ▷ D) := by
    rw [h]; unfold doublePass; simp only [Category.assoc]
  have ff : ((φ.hom ▷ X) ≫ (Zo ◁ φ.hom)) ≫ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv)) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (Zo ◁ φ.hom), MonoidalCategory.whisker_exchange]
    simp only [Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id]
  have rhs : (α_ D Zo Zo).inv ≫ (conjPass φ Γ' ▷ Zo) ≫ (α_ Zo D Zo).hom ≫ (Zo ◁ conjPass φ Γ') ≫
      (α_ Zo Zo D).inv = doublePass (conjPass φ Γ') := rfl
  rw [reassoc_of% rhs, doublePass_conj]
  calc (D ◁ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv) ≫ mP ≫ φ.hom)) ≫ conjPass φ Γ'
      = (D ◁ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv))) ≫ ((D ◁ mP) ≫ Γ') ≫ (φ.hom ▷ D) := by
        unfold conjPass
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc D φ.hom φ.inv, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (D ◁ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv))) ≫ doublePass Γ' ≫
          ((((φ.hom ▷ X) ≫ (Zo ◁ φ.hom)) ≫ ((φ.inv ▷ Zo) ≫ (X ◁ φ.inv))) ▷ D) ≫ (mP ▷ D) ≫
          (φ.hom ▷ D) := by
        rw [hd, ff, MonoidalCategory.id_whiskerRight, Category.id_comp]
        simp only [Category.assoc]
    _ = _ := by simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- **Transport of the unit square through the algebra**, for the unit `u φ` on `Zo`. -/
theorem conjPass_throughUnit (uP : 𝟙_ C ⟶ X)
    (h : (ρ_ D).inv ≫ (D ◁ uP) ≫ Γ' = (λ_ D).inv ≫ (uP ▷ D)) :
    (ρ_ D).inv ≫ (D ◁ (uP ≫ φ.hom)) ≫ conjPass φ Γ' = (λ_ D).inv ≫ ((uP ≫ φ.hom) ▷ D) := by
  unfold conjPass
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc D φ.hom φ.inv, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% h,
    MonoidalCategory.comp_whiskerRight]

end Transport

section Dagger

open SymPlGH.Evaluation.Odd.Structure

variable {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d : MonoidalDagger C'} {D' A' X' Zo' : C'}

/-- **The cabled S-host passage is unitary** when its two strands are. -/
def hostPassage (R : Passage d D' D') (S : Passage d D' A') : Passage d D' (D' ⊗ A') where
  map := hostPass R.map S.map
  unitary_left := by
    unfold hostPass
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, S.unitary_left, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      R.unitary_left, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  unitary_right := by
    unfold hostPass
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, R.unitary_right,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, S.unitary_right, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id]

/-- **A unitary passage read through a unitary isomorphism is unitary.** -/
def conjPassage (φ : X' ≅ Zo') (hφ : d.adjoint φ.hom = φ.inv) (Γ : Passage d D' X') :
    Passage d D' Zo' where
  map := conjPass φ Γ.map
  unitary_left := by
    have hφ' : d.adjoint φ.inv = φ.hom := by rw [← hφ, d.adjoint_adjoint]
    unfold conjPass
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hφ, hφ',
      Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, reassoc_of% Γ.unitary_left,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  unitary_right := by
    have hφ' : d.adjoint φ.inv = φ.hom := by rw [← hφ, d.adjoint_adjoint]
    unfold conjPass
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hφ, hφ',
      Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% Γ.unitary_right,
      ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]

end Dagger

end SymPlGH.Evaluation.Odd.Chains
