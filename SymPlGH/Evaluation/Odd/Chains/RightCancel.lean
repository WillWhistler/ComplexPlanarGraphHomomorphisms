module

public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent

/-!
# Cancellation of an invertible bimodule against its right algebra (Section 15)

Section 15: every left `A`-linear map `M ⊗_K Y → M ⊗_K Y'` is
`(r ⊗ I)(I ⊗ β)` for a unique left `K`-linear `β : Y → N ⊗_K Y'`; the equivalence by `M` identifies
maps `MY → MY'` linear on the left over `A`
with left `N_0`-linear maps `N_0Y → N_0Y'`, determined on `1 ⊗ Y`.

A `RightMorita` datum is an object `M` with a right action `r` of a special dagger Frobenius algebra `N` and a
map `φ : Mᵛ ⊗ M → N` that is right `N`-linear and coisometric (`φ φ^* = 1`: the curry of `r` rescaled; in the
proof of Lemma 15.16 the right-action curry `j : N → Mᵛ M`, multiplied by `h_R^(1/2)`, is an
isometry). The composite `Θ = r (1_M ⊗ φ) : (M Mᵛ) M → M` is the left action of `M ⊗_N Mᵛ = A` on
`M`. A map `F : M X → M Y` commuting with `Θ` (`RightMorita.ThetaLinear`) is `(r ⊗ 1)(1_M ⊗ β)` for
`β = cancel F` (`RightMorita.eq_lift_cancel`), and `β` is unique (`RightMorita.cancel_lift`,
`RightMorita.lift_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A right Morita datum** (Section 15): `M` with a unital associative right action of `N` and
a right `N`-linear coisometry `φ : Mᵛ ⊗ M → N`. -/
structure RightMorita (d : MonoidalDagger C) where
  M : C
  Md : C
  N : FrobeniusAlgebra d
  r : M ⊗ N.obj ⟶ M
  φ : Md ⊗ M ⟶ N.obj
  r_assoc : (M ◁ N.mul) ≫ r = (α_ M N.obj N.obj).inv ≫ (r ▷ N.obj) ≫ r
  r_unit : (ρ_ M).inv ≫ (M ◁ N.unit) ≫ r = 𝟙 M
  φ_linear : (Md ◁ r) ≫ φ = (α_ Md M N.obj).inv ≫ (φ ▷ N.obj) ≫ N.mul
  φ_coiso : d.adjoint φ ≫ φ = 𝟙 N.obj

namespace RightMorita

variable (R : RightMorita d)

/-- The left action `Θ = r (1_M ⊗ φ)` of `M Mᵛ` on `M`. -/
def theta : (R.M ⊗ R.Md) ⊗ R.M ⟶ R.M := (α_ R.M R.Md R.M).hom ≫ (R.M ◁ R.φ) ≫ R.r

/-- `F` commutes with `Θ` on the left factor. -/
def ThetaLinear {X Y : C} (F : R.M ⊗ X ⟶ R.M ⊗ Y) : Prop :=
  ((R.M ⊗ R.Md) ◁ F) ≫ (α_ (R.M ⊗ R.Md) R.M Y).inv ≫ (R.theta ▷ Y) =
    (α_ (R.M ⊗ R.Md) R.M X).inv ≫ (R.theta ▷ X) ≫ F

/-- The map `(r ⊗ 1)(1_M ⊗ β) : M X → M Y` of `β : X → N Y`. -/
def lift {X Y : C} (β : X ⟶ R.N.obj ⊗ Y) : R.M ⊗ X ⟶ R.M ⊗ Y :=
  (R.M ◁ β) ≫ (α_ R.M R.N.obj Y).inv ≫ (R.r ▷ Y)

/-- **Cancellation**: insert `φ^* η_N`, apply `1_(Mᵛ) ⊗ F` and contract by `φ`. -/
def cancel {X Y : C} (F : R.M ⊗ X ⟶ R.M ⊗ Y) : X ⟶ R.N.obj ⊗ Y :=
  (λ_ X).inv ≫ ((R.N.unit ≫ d.adjoint R.φ) ▷ X) ≫ (α_ R.Md R.M X).hom ≫ (R.Md ◁ F) ≫
    (α_ R.Md R.M Y).inv ≫ (R.φ ▷ Y)

/-- The right action of the unit of `N` on `M` is the right unitor. -/
theorem unit_r : (R.M ◁ R.N.unit) ≫ R.r = (ρ_ R.M).hom := by
  calc (R.M ◁ R.N.unit) ≫ R.r = (ρ_ R.M).hom ≫ ((ρ_ R.M).inv ≫ (R.M ◁ R.N.unit) ≫ R.r) := by simp
    _ = (ρ_ R.M).hom := by rw [R.r_unit, Category.comp_id]

/-- **`Θ`-linear maps are lifts** (Proof Step 5(ii)). -/
theorem eq_lift_cancel {X Y : C} (F : R.M ⊗ X ⟶ R.M ⊗ Y) (lin : R.ThetaLinear F) :
    F = R.lift (R.cancel F) := by
  have ins : 𝟙 (R.M ⊗ X) = ((R.M ◁ (λ_ X).inv) ≫ (R.M ◁ ((R.N.unit ≫ d.adjoint R.φ) ▷ X)) ≫
      (R.M ◁ (α_ R.Md R.M X).hom) ≫ (α_ R.M R.Md (R.M ⊗ X)).inv) ≫
      (α_ (R.M ⊗ R.Md) R.M X).inv ≫ (R.theta ▷ X) := by
    have e : ((R.M ◁ (λ_ X).inv) ≫ (R.M ◁ ((R.N.unit ≫ d.adjoint R.φ) ▷ X)) ≫
        (R.M ◁ (α_ R.Md R.M X).hom) ≫ (α_ R.M R.Md (R.M ⊗ X)).inv) ≫
        (α_ (R.M ⊗ R.Md) R.M X).inv ≫ (R.theta ▷ X) =
        (R.M ◁ (λ_ X).inv) ≫ (α_ R.M (𝟙_ C) X).inv ≫
          (((R.M ◁ (R.N.unit ≫ d.adjoint R.φ ≫ R.φ)) ≫ R.r) ▷ X) := by
      unfold theta; monoidal
    rw [e, R.φ_coiso, Category.comp_id, R.unit_r]
    monoidal
  calc F = 𝟙 (R.M ⊗ X) ≫ F := (Category.id_comp F).symm
    _ = ((R.M ◁ (λ_ X).inv) ≫ (R.M ◁ ((R.N.unit ≫ d.adjoint R.φ) ▷ X)) ≫
          (R.M ◁ (α_ R.Md R.M X).hom) ≫ (α_ R.M R.Md (R.M ⊗ X)).inv) ≫
          ((R.M ⊗ R.Md) ◁ F) ≫ (α_ (R.M ⊗ R.Md) R.M Y).inv ≫ (R.theta ▷ Y) := by
        unfold ThetaLinear at lin
        rw [lin]; conv_lhs => rw [ins]
        simp only [Category.assoc]
    _ = R.lift (R.cancel F) := by
        unfold lift cancel theta; monoidal

/-- **The lift determines `β`** (uniqueness in Proof Step 5(ii)). -/
theorem cancel_lift {X Y : C} (β : X ⟶ R.N.obj ⊗ Y) : R.cancel (R.lift β) = β := by
  have lin := R.φ_linear
  calc R.cancel (R.lift β)
      = (λ_ X).inv ≫ ((R.N.unit ≫ d.adjoint R.φ) ▷ X) ≫ ((R.Md ⊗ R.M) ◁ β) ≫
          (α_ (R.Md ⊗ R.M) R.N.obj Y).inv ≫ ((α_ R.Md R.M R.N.obj).hom ▷ Y) ≫
          (((R.Md ◁ R.r) ≫ R.φ) ▷ Y) := by
        unfold cancel lift; monoidal
    _ = (λ_ X).inv ≫ ((R.N.unit ≫ d.adjoint R.φ) ▷ X) ≫ ((R.Md ⊗ R.M) ◁ β) ≫
          (R.φ ▷ (R.N.obj ⊗ Y)) ≫ (α_ R.N.obj R.N.obj Y).inv ≫ (R.N.mul ▷ Y) := by
        rw [lin]; monoidal
    _ = (λ_ X).inv ≫ ((R.N.unit ≫ d.adjoint R.φ) ▷ X) ≫ (R.φ ▷ X) ≫ (R.N.obj ◁ β) ≫
          (α_ R.N.obj R.N.obj Y).inv ≫ (R.N.mul ▷ Y) := by
        rw [MonoidalCategory.whisker_exchange_assoc]
    _ = (λ_ X).inv ≫ (R.N.unit ▷ X) ≫ (R.N.obj ◁ β) ≫
          (α_ R.N.obj R.N.obj Y).inv ≫ (R.N.mul ▷ Y) := by
        rw [← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc, R.φ_coiso,
          Category.comp_id]
    _ = β ≫ ((λ_ (R.N.obj ⊗ Y)).inv ≫ (R.N.unit ▷ (R.N.obj ⊗ Y)) ≫
          (α_ R.N.obj R.N.obj Y).inv ≫ (R.N.mul ▷ Y)) := by
        rw [← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
    _ = β := by
        have u : (λ_ (R.N.obj ⊗ Y)).inv ≫ (R.N.unit ▷ (R.N.obj ⊗ Y)) ≫
            (α_ R.N.obj R.N.obj Y).inv ≫ (R.N.mul ▷ Y) =
            ((λ_ R.N.obj).inv ≫ (R.N.unit ▷ R.N.obj) ≫ R.N.mul) ▷ Y := by monoidal
        rw [u, R.N.unit_mul, MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- Lifting through the invertible bimodule is injective. -/
theorem lift_injective {X Y : C} {β β' : X ⟶ R.N.obj ⊗ Y} (e : R.lift β = R.lift β') : β = β' := by
  rw [← R.cancel_lift β, ← R.cancel_lift β', e]

/-- `Θ` commutes with the right action. -/
theorem theta_r : ((R.M ⊗ R.Md) ◁ R.r) ≫ R.theta =
    (α_ (R.M ⊗ R.Md) R.M R.N.obj).inv ≫ (R.theta ▷ R.N.obj) ≫ R.r := by
  have lin := R.φ_linear
  have ra := R.r_assoc
  calc ((R.M ⊗ R.Md) ◁ R.r) ≫ R.theta
      = (α_ R.M R.Md (R.M ⊗ R.N.obj)).hom ≫ (R.M ◁ ((R.Md ◁ R.r) ≫ R.φ)) ≫ R.r := by
        unfold theta; monoidal
    _ = (α_ R.M R.Md (R.M ⊗ R.N.obj)).hom ≫ (R.M ◁ (α_ R.Md R.M R.N.obj).inv) ≫
          (R.M ◁ (R.φ ▷ R.N.obj)) ≫ ((R.M ◁ R.N.mul) ≫ R.r) := by
        rw [lin]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [ra]; unfold theta; monoidal

/-- Lifting commutes with precomposition. -/
theorem lift_precomp {X' X Y : C} (g : X' ⟶ X) (β : X ⟶ R.N.obj ⊗ Y) :
    (R.M ◁ g) ≫ R.lift β = R.lift (g ≫ β) := by
  unfold lift; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Lifting commutes with postcomposition. -/
theorem lift_postcomp {X Y Y' : C} (β : X ⟶ R.N.obj ⊗ Y) (f : Y ⟶ Y') :
    R.lift β ≫ (R.M ◁ f) = R.lift (β ≫ (R.N.obj ◁ f)) := by
  unfold lift
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whisker_exchange, MonoidalCategory.associator_inv_naturality_right_assoc]

/-- Lifting commutes with right whiskering. -/
theorem lift_whiskerRight {X Y : C} (β : X ⟶ R.N.obj ⊗ Y) (Z : C) :
    (α_ R.M X Z).inv ≫ (R.lift β ▷ Z) ≫ (α_ R.M Y Z).hom =
      R.lift ((β ▷ Z) ≫ (α_ R.N.obj Y Z).hom) := by
  unfold lift; monoidal

/-- The composite of two lifts is the lift of the composite through the multiplication of `N`. -/
theorem lift_comp {X Y Z : C} (β : X ⟶ R.N.obj ⊗ Y) (γ : Y ⟶ R.N.obj ⊗ Z) :
    R.lift β ≫ R.lift γ =
      R.lift (β ≫ (R.N.obj ◁ γ) ≫ (α_ R.N.obj R.N.obj Z).inv ≫ (R.N.mul ▷ Z)) := by
  have ra := R.r_assoc
  calc R.lift β ≫ R.lift γ
      = (R.M ◁ β) ≫ (α_ R.M R.N.obj Y).inv ≫ ((R.M ⊗ R.N.obj) ◁ γ) ≫ (R.r ▷ (R.N.obj ⊗ Z)) ≫
          (α_ R.M R.N.obj Z).inv ≫ (R.r ▷ Z) := by
        unfold lift
        simp only [Category.assoc]
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = (R.M ◁ β) ≫ (R.M ◁ (R.N.obj ◁ γ)) ≫ (α_ R.M R.N.obj (R.N.obj ⊗ Z)).inv ≫
          (α_ (R.M ⊗ R.N.obj) R.N.obj Z).inv ≫ (((R.r ▷ R.N.obj) ≫ R.r) ▷ Z) := by monoidal
    _ = _ := by
        have e : (R.r ▷ R.N.obj) ≫ R.r = (α_ R.M R.N.obj R.N.obj).hom ≫ (R.M ◁ R.N.mul) ≫ R.r := by
          rw [ra]; simp
        rw [e]; unfold lift; monoidal

/-- The lift of the unit of `N` is the identity. -/
theorem lift_unit {X : C} : R.lift ((λ_ X).inv ≫ (R.N.unit ▷ X)) = 𝟙 (R.M ⊗ X) := by
  have h : R.lift ((λ_ X).inv ≫ (R.N.unit ▷ X)) =
      (R.M ◁ (λ_ X).inv) ≫ (α_ R.M (𝟙_ C) X).inv ≫ (((R.M ◁ R.N.unit) ≫ R.r) ▷ X) := by
    unfold lift; monoidal
  rw [h, R.unit_r]; monoidal


end RightMorita

end SymPlGH.Evaluation.Odd.Chains
