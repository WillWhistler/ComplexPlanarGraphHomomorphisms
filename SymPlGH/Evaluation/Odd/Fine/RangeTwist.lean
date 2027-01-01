module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusCut
public import SymPlGH.Evaluation.Odd.Fine.OpenedTwist

/-!
# The twist of two range Frobenius algebras by a crossing commuting with their projections (Section 15)

Section 15 (the twisted tensor product of two special algebras is special),
Lemma 15.16 (the middle interchange of the two factor products).

For range Frobenius algebras `A_R` on `H_R` and `A_L` on `H_L` and a unitary `x : H_L ⊗ H_R → H_R ⊗ H_L` commuting with
the two projections in their slots:

* `RangeFrobenius.cable_proj_comm`: `x` commutes with the tensor of the projections;
* `RangeFrobenius.rangeTwist`: the restriction of `x` to the ranges, a map of ranges;
* `RangeFrobenius.rangeTwist_unitary`, `rangeTwist_unitary'`, `rangeTwist_natR`, `rangeTwist_natL`,
  `rangeTwist_unitR`, `rangeTwist_unitL`: on the underlying maps every projection moves to the input, where the
  passages of `x` written on `H` apply;
* `RangeFrobenius.twistPassage_of_cable`: **when `x` passes the product and the unit of `A_R` in the slot of `A_R`
  and those of `A_L` in the slot of `A_L`, written on `H`, the restriction is a twist of the Frobenius algebras of the
  ranges** (`TwistPassage.of_passing`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open RangeMaps

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RangeFrobenius

variable {D : MonoidalDagger C} {HR HL : C} (AR : RangeFrobenius D HR) (AL : RangeFrobenius D HL)
  {x : HL ⊗ HR ⟶ HR ⊗ HL}

/-- A crossing commuting with the two projections in their slots commutes with their tensor. -/
theorem cable_proj_comm (commL : (AL.e ▷ HR) ≫ x = x ≫ (HR ◁ AL.e))
    (commR : (HL ◁ AR.e) ≫ x = x ≫ (AR.e ▷ HL)) : (AL.e ⊗ₘ AR.e) ≫ x = x ≫ (AR.e ⊗ₘ AL.e) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, commR, ← Category.assoc, commL, Category.assoc,
    ← MonoidalCategory.tensorHom_def']

/-- **The restriction of a crossing commuting with the projections to the ranges**, as a map of ranges. -/
def rangeTwist (comm : (AL.e ⊗ₘ AR.e) ≫ x = x ≫ (AR.e ⊗ₘ AL.e)) : AL.rObj ⊗ AR.rObj ⟶ AR.rObj ⊗ AL.rObj :=
  rangeHom ((AL.e ⊗ₘ AR.e) ≫ x) (by
    change (AL.e ⊗ₘ AR.e) ≫ ((AL.e ⊗ₘ AR.e) ≫ x) ≫ (AR.e ⊗ₘ AL.e) = (AL.e ⊗ₘ AR.e) ≫ x
    rw [Category.assoc, ← comm, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, AL.e_idem,
      AR.e_idem, tensorHom_comp_tensorHom, AL.e_idem, AR.e_idem])

variable (comm : (AL.e ⊗ₘ AR.e) ≫ x = x ≫ (AR.e ⊗ₘ AL.e))

/-- If `x` is a coisometry, the adjoint of the range twist followed by the twist is the identity. -/
theorem rangeTwist_unitary (unitary : D.adjoint x ≫ x = 𝟙 _) :
    (DaggerKaroubi.monoidalDagger D).adjoint (AR.rangeTwist AL comm) ≫ AR.rangeTwist AL comm = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change D.adjoint ((AL.e ⊗ₘ AR.e) ≫ x) ≫ (AL.e ⊗ₘ AR.e) ≫ x = AR.e ⊗ₘ AL.e
  rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, AL.e_adj, AR.e_adj, Category.assoc, ← Category.assoc
    (AL.e ⊗ₘ AR.e), tensorHom_comp_tensorHom, AL.e_idem, AR.e_idem, comm, ← Category.assoc, unitary,
    Category.id_comp]

/-- If `x` is an isometry, the range twist followed by its adjoint is the identity. -/
theorem rangeTwist_unitary' (unitary' : x ≫ D.adjoint x = 𝟙 _) :
    AR.rangeTwist AL comm ≫ (DaggerKaroubi.monoidalDagger D).adjoint (AR.rangeTwist AL comm) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change ((AL.e ⊗ₘ AR.e) ≫ x) ≫ D.adjoint ((AL.e ⊗ₘ AR.e) ≫ x) = AL.e ⊗ₘ AR.e
  rw [D.adjoint_comp, DaggerKaroubi.adjoint_tensor D, AL.e_adj, AR.e_adj, Category.assoc,
    ← Category.assoc x, unitary', Category.id_comp, tensorHom_comp_tensorHom, AL.e_idem, AR.e_idem]

/-! #### Projections next to the crossing -/

include comm in
private theorem whiskerRight_x_proj (Z : C) (q : Z ⟶ Z) :
    (x ▷ Z) ≫ ((AR.e ⊗ₘ AL.e) ⊗ₘ q) = ((AL.e ⊗ₘ AR.e) ⊗ₘ q) ≫ (x ▷ Z) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, comm]

include comm in
private theorem whiskerLeft_x_proj (Z : C) (q : Z ⟶ Z) :
    (Z ◁ x) ≫ (q ⊗ₘ (AR.e ⊗ₘ AL.e)) = (q ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ (Z ◁ x) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, comm]

private theorem tensor_idem {X Y : C} {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p) (hq : q ≫ q = q) :
    ∀ (Z : C) (k : X ⊗ Y ⟶ Z), (p ⊗ₘ q) ≫ (p ⊗ₘ q) ≫ k = (p ⊗ₘ q) ≫ k := fun _ k => by
  rw [← Category.assoc, tensorHom_comp_tensorHom, hp, hq]

private theorem tensor_idem₂ {X Y : C} {p : X ⟶ X} {q : Y ⟶ Y} (hp : p ≫ p = p) (hq : q ≫ q = q) :
    (p ⊗ₘ q) ≫ (p ⊗ₘ q) = p ⊗ₘ q := by
  rw [tensorHom_comp_tensorHom, hp, hq]

/-! #### The passages of the products and the units -/

/-- **The restriction passes the product of `A_R`** in the slot of `A_R`. -/
theorem rangeTwist_natR
    (natR : (HL ◁ AR.mul) ≫ x = ((α_ HL HR HR).inv ≫ (x ▷ HR) ≫ (α_ HR HL HR).hom ≫ (HR ◁ x) ≫
      (α_ HR HR HL).inv) ≫ (AR.mul ▷ HL)) :
    (AL.rObj ◁ AR.rMul) ≫ AR.rangeTwist AL comm = ((α_ AL.rObj AR.rObj AR.rObj).inv ≫
      (AR.rangeTwist AL comm ▷ AR.rObj) ≫ (α_ AR.rObj AL.rObj AR.rObj).hom ≫ (AR.rObj ◁ AR.rangeTwist AL comm) ≫
        (α_ AR.rObj AR.rObj AL.rObj).inv) ≫ (AR.rMul ▷ AL.rObj) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (AL.e ⊗ₘ AR.mul) ≫ (AL.e ⊗ₘ AR.e) ≫ x =
    (((AL.e ⊗ₘ (AR.e ⊗ₘ AR.e)) ≫ (α_ HL HR HR).inv) ≫ (((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AR.e) ≫
      (((AR.e ⊗ₘ AL.e) ⊗ₘ AR.e) ≫ (α_ HR HL HR).hom) ≫ (AR.e ⊗ₘ ((AL.e ⊗ₘ AR.e) ≫ x)) ≫
        ((AR.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HR HR HL).inv)) ≫ (AR.mul ⊗ₘ AL.e)
  have s1 : ((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AR.e = ((AL.e ⊗ₘ AR.e) ⊗ₘ AR.e) ≫ (x ▷ HR) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have s2 : AR.e ⊗ₘ ((AL.e ⊗ₘ AR.e) ≫ x) = (AR.e ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ (HR ◁ x) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have s3 : AR.mul ⊗ₘ AL.e = ((AR.e ⊗ₘ AR.e) ⊗ₘ AL.e) ≫ (AR.mul ▷ HL) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, AR.tensor_mul]
  have m1 : ∀ {Y : C} (k : (HL ⊗ HR) ⊗ HR ⟶ Y), (α_ HL HR HR).inv ≫ ((AL.e ⊗ₘ AR.e) ⊗ₘ AR.e) ≫ k =
      (AL.e ⊗ₘ (AR.e ⊗ₘ AR.e)) ≫ (α_ HL HR HR).inv ≫ k := fun k => by
    rw [MonoidalCategory.associator_inv_naturality_assoc]
  have m2 : ∀ {Y : C} (k : (HR ⊗ HL) ⊗ HR ⟶ Y), (x ▷ HR) ≫ ((AR.e ⊗ₘ AL.e) ⊗ₘ AR.e) ≫ k =
      ((AL.e ⊗ₘ AR.e) ⊗ₘ AR.e) ≫ (x ▷ HR) ≫ k := fun k => by
    rw [← Category.assoc, whiskerRight_x_proj AR AL comm, Category.assoc]
  have m3 : ∀ {Y : C} (k : HR ⊗ (HL ⊗ HR) ⟶ Y), (α_ HR HL HR).hom ≫ (AR.e ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ k =
      ((AR.e ⊗ₘ AL.e) ⊗ₘ AR.e) ≫ (α_ HR HL HR).hom ≫ k := fun k => by
    rw [MonoidalCategory.associator_naturality_assoc]
  have m4 : ∀ {Y : C} (k : HR ⊗ (HR ⊗ HL) ⟶ Y), (HR ◁ x) ≫ (AR.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ k =
      (AR.e ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ (HR ◁ x) ≫ k := fun k => by
    rw [← Category.assoc, whiskerLeft_x_proj AR AL comm, Category.assoc]
  have m5 : ∀ {Y : C} (k : (HR ⊗ HR) ⊗ HL ⟶ Y), (α_ HR HR HL).inv ≫ ((AR.e ⊗ₘ AR.e) ⊗ₘ AL.e) ≫ k =
      (AR.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HR HR HL).inv ≫ k := fun k => by
    rw [MonoidalCategory.associator_inv_naturality_assoc]
  have i0 := tensor_idem AL.e_idem (tensor_idem₂ AR.e_idem AR.e_idem)
  have i1 := tensor_idem (tensor_idem₂ AL.e_idem AR.e_idem) AR.e_idem
  have i2 := tensor_idem (tensor_idem₂ AR.e_idem AL.e_idem) AR.e_idem
  have i3 := tensor_idem AR.e_idem (tensor_idem₂ AL.e_idem AR.e_idem)
  have i4 := tensor_idem AR.e_idem (tensor_idem₂ AR.e_idem AL.e_idem)
  have hL : (AL.e ⊗ₘ AR.mul) ≫ (AL.e ⊗ₘ AR.e) ≫ x = (AL.e ⊗ₘ (AR.e ⊗ₘ AR.e)) ≫ (HL ◁ AR.mul) ≫ x := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, AL.e_idem, AR.mul_proj, ← Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, AR.tensor_mul]
  rw [hL, s1, s2, s3]
  simp only [Category.assoc]
  simp only [m5, m4, i4, m3, i3, m2, i2, m1, i1, i0]
  rw [natR]
  simp only [Category.assoc]

/-- **The restriction passes the product of `A_L`** in the slot of `A_L`. -/
theorem rangeTwist_natL
    (nat_l : (AL.mul ▷ HR) ≫ x = (α_ HL HL HR).hom ≫ (HL ◁ x) ≫ (α_ HL HR HL).inv ≫ (x ▷ HL) ≫
      (α_ HR HL HL).hom ≫ (HR ◁ AL.mul)) :
    (AL.rMul ▷ AR.rObj) ≫ AR.rangeTwist AL comm = (α_ AL.rObj AL.rObj AR.rObj).hom ≫
      (AL.rObj ◁ AR.rangeTwist AL comm) ≫ (α_ AL.rObj AR.rObj AL.rObj).inv ≫ (AR.rangeTwist AL comm ▷ AL.rObj) ≫
        (α_ AR.rObj AL.rObj AL.rObj).hom ≫ (AR.rObj ◁ AL.rMul) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (AL.mul ⊗ₘ AR.e) ≫ (AL.e ⊗ₘ AR.e) ≫ x =
    (((AL.e ⊗ₘ AL.e) ⊗ₘ AR.e) ≫ (α_ HL HL HR).hom) ≫ (AL.e ⊗ₘ ((AL.e ⊗ₘ AR.e) ≫ x)) ≫
      ((AL.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HL HR HL).inv) ≫ (((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AL.e) ≫
        (((AR.e ⊗ₘ AL.e) ⊗ₘ AL.e) ≫ (α_ HR HL HL).hom) ≫ (AR.e ⊗ₘ AL.mul)
  have s1 : AL.e ⊗ₘ ((AL.e ⊗ₘ AR.e) ≫ x) = (AL.e ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ (HL ◁ x) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have s2 : ((AL.e ⊗ₘ AR.e) ≫ x) ⊗ₘ AL.e = ((AL.e ⊗ₘ AR.e) ⊗ₘ AL.e) ≫ (x ▷ HL) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have s3 : AR.e ⊗ₘ AL.mul = (AR.e ⊗ₘ (AL.e ⊗ₘ AL.e)) ≫ (HR ◁ AL.mul) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, AL.tensor_mul]
  have m1 : ∀ {Y : C} (k : HL ⊗ (HL ⊗ HR) ⟶ Y), (α_ HL HL HR).hom ≫ (AL.e ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ k =
      ((AL.e ⊗ₘ AL.e) ⊗ₘ AR.e) ≫ (α_ HL HL HR).hom ≫ k := fun k => by
    rw [MonoidalCategory.associator_naturality_assoc]
  have m2 : ∀ {Y : C} (k : HL ⊗ (HR ⊗ HL) ⟶ Y), (HL ◁ x) ≫ (AL.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ k =
      (AL.e ⊗ₘ (AL.e ⊗ₘ AR.e)) ≫ (HL ◁ x) ≫ k := fun k => by
    rw [← Category.assoc, whiskerLeft_x_proj AR AL comm, Category.assoc]
  have m3 : ∀ {Y : C} (k : (HL ⊗ HR) ⊗ HL ⟶ Y), (α_ HL HR HL).inv ≫ ((AL.e ⊗ₘ AR.e) ⊗ₘ AL.e) ≫ k =
      (AL.e ⊗ₘ (AR.e ⊗ₘ AL.e)) ≫ (α_ HL HR HL).inv ≫ k := fun k => by
    rw [MonoidalCategory.associator_inv_naturality_assoc]
  have m4 : ∀ {Y : C} (k : (HR ⊗ HL) ⊗ HL ⟶ Y), (x ▷ HL) ≫ ((AR.e ⊗ₘ AL.e) ⊗ₘ AL.e) ≫ k =
      ((AL.e ⊗ₘ AR.e) ⊗ₘ AL.e) ≫ (x ▷ HL) ≫ k := fun k => by
    rw [← Category.assoc, whiskerRight_x_proj AR AL comm, Category.assoc]
  have m5 : ∀ {Y : C} (k : HR ⊗ (HL ⊗ HL) ⟶ Y), (α_ HR HL HL).hom ≫ (AR.e ⊗ₘ (AL.e ⊗ₘ AL.e)) ≫ k =
      ((AR.e ⊗ₘ AL.e) ⊗ₘ AL.e) ≫ (α_ HR HL HL).hom ≫ k := fun k => by
    rw [MonoidalCategory.associator_naturality_assoc]
  have i0 := tensor_idem (tensor_idem₂ AL.e_idem AL.e_idem) AR.e_idem
  have i1 := tensor_idem AL.e_idem (tensor_idem₂ AL.e_idem AR.e_idem)
  have i2 := tensor_idem AL.e_idem (tensor_idem₂ AR.e_idem AL.e_idem)
  have i3 := tensor_idem (tensor_idem₂ AL.e_idem AR.e_idem) AL.e_idem
  have i4 := tensor_idem (tensor_idem₂ AR.e_idem AL.e_idem) AL.e_idem
  have hL : (AL.mul ⊗ₘ AR.e) ≫ (AL.e ⊗ₘ AR.e) ≫ x = ((AL.e ⊗ₘ AL.e) ⊗ₘ AR.e) ≫ (AL.mul ▷ HR) ≫ x := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, AL.mul_proj, AR.e_idem, ← Category.assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.comp_id, AL.tensor_mul]
  rw [hL, s1, s2, s3]
  simp only [Category.assoc]
  simp only [m5, m4, i4, m3, i3, m2, i2, m1, i1, i0]
  rw [nat_l]

/-- **The restriction passes the unit of `A_R`** in the slot of `A_R`. -/
theorem rangeTwist_unitR (unitR : (HL ◁ AR.unit) ≫ x = ((ρ_ HL).hom ≫ (λ_ HL).inv) ≫ (AR.unit ▷ HL)) :
    (AL.rObj ◁ AR.rUnit) ≫ AR.rangeTwist AL comm =
      ((ρ_ AL.rObj).hom ≫ (λ_ AL.rObj).inv) ≫ (AR.rUnit ▷ AL.rObj) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (AL.e ⊗ₘ AR.unit) ≫ (AL.e ⊗ₘ AR.e) ≫ x =
    (((AL.e ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ HL).hom) ≫ (AL.e ≫ (λ_ HL).inv)) ≫ (AR.unit ⊗ₘ AL.e)
  have hρ : (AL.e ▷ 𝟙_ C) ≫ (ρ_ HL).hom = (ρ_ HL).hom ≫ AL.e := MonoidalCategory.rightUnitor_naturality AL.e
  have hlu : (λ_ HL).inv ≫ (𝟙_ C ◁ AL.e) = AL.e ≫ (λ_ HL).inv :=
    (MonoidalCategory.leftUnitor_inv_naturality AL.e).symm
  have hl : (AL.e ⊗ₘ AR.unit) ≫ (AL.e ⊗ₘ AR.e) ≫ x = (ρ_ HL).hom ≫ AL.e ≫ (λ_ HL).inv ≫ (AR.unit ▷ HL) := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, AL.e_idem, AR.unit_supp,
      MonoidalCategory.tensorHom_def AL.e AR.unit, Category.assoc, unitR]
    simp only [Category.assoc, reassoc_of% hρ]
  rw [hl, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_def' AR.unit AL.e]
  simp only [Category.assoc, reassoc_of% hρ, reassoc_of% hlu, reassoc_of% AL.e_idem]

/-- **The restriction passes the unit of `A_L`** in the slot of `A_L`. -/
theorem rangeTwist_unitL (commR : (HL ◁ AR.e) ≫ x = x ≫ (AR.e ▷ HL))
    (unitL : (λ_ HR).inv ≫ (AL.unit ▷ HR) ≫ x = (ρ_ HR).inv ≫ (HR ◁ AL.unit)) :
    (λ_ AR.rObj).inv ≫ (AL.rUnit ▷ AR.rObj) ≫ AR.rangeTwist AL comm =
      (ρ_ AR.rObj).inv ≫ (AR.rObj ◁ AL.rUnit) := by
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  change (AR.e ≫ (λ_ HR).inv) ≫ (AL.unit ⊗ₘ AR.e) ≫ (AL.e ⊗ₘ AR.e) ≫ x = (AR.e ≫ (ρ_ HR).inv) ≫ (AR.e ⊗ₘ AL.unit)
  have h1 : (AL.unit ⊗ₘ AR.e) ≫ (AL.e ⊗ₘ AR.e) ≫ x = (AL.unit ▷ HR) ≫ x ≫ (AR.e ▷ HL) := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, AL.unit_supp, AR.e_idem,
      MonoidalCategory.tensorHom_def AL.unit AR.e, Category.assoc, commR]
  rw [h1, MonoidalCategory.tensorHom_def' AR.e AL.unit]
  simp only [Category.assoc, reassoc_of% unitL]

/-- **The restriction of a crossing commuting with the projections and passing the products and the units written on
`H` is a twist of the Frobenius algebras of the ranges** (Lemma 15.16). -/
theorem twistPassage_of_cable (unitary : D.adjoint x ≫ x = 𝟙 _) (unitary' : x ≫ D.adjoint x = 𝟙 _)
    (commR : (HL ◁ AR.e) ≫ x = x ≫ (AR.e ▷ HL))
    (natR : (HL ◁ AR.mul) ≫ x = ((α_ HL HR HR).inv ≫ (x ▷ HR) ≫ (α_ HR HL HR).hom ≫ (HR ◁ x) ≫
      (α_ HR HR HL).inv) ≫ (AR.mul ▷ HL))
    (nat_l : (AL.mul ▷ HR) ≫ x = (α_ HL HL HR).hom ≫ (HL ◁ x) ≫ (α_ HL HR HL).inv ≫ (x ▷ HL) ≫
      (α_ HR HL HL).hom ≫ (HR ◁ AL.mul))
    (unitR : (HL ◁ AR.unit) ≫ x = ((ρ_ HL).hom ≫ (λ_ HL).inv) ≫ (AR.unit ▷ HL))
    (unitL : (λ_ HR).inv ≫ (AL.unit ▷ HR) ≫ x = (ρ_ HR).inv ≫ (HR ◁ AL.unit)) :
    Fine.TwistPassage AR.rFrob AL.rFrob (AR.rangeTwist AL comm) :=
  Fine.TwistPassage.of_passing (AR.rangeTwist_unitary AL comm unitary) (AR.rangeTwist_unitary' AL comm unitary')
    (AR.rangeTwist_natR AL comm natR) (AR.rangeTwist_natL AL comm nat_l) (AR.rangeTwist_unitR AL comm unitR)
    (AR.rangeTwist_unitL AL comm commR unitL)

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure
