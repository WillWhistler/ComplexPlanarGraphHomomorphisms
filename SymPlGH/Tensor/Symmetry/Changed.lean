module

public import SymPlGH.Tensor.Symmetry.Parity

/-!
# The changed symmetry

Theorem 13.32: changing `c` by a minus sign on the product of two minus summands keeps the two cabling laws,
by multiplication of the signs, and keeps naturality, involutivity and the braid relation.

The sign operator `σ X Y = 1 − 2 (p_X ⊗ p_Y)` on `X ⊗ Y` (`signOp`) is a self-adjoint
involution, natural, and moved by the symmetry to `σ Y X`. The changed symmetry is
`c' = c σ` (`changedBraiding`). Its hexagons reduce to those of `c` by the graded
multiplicativity `parity_tensor`: conjugated by the associator, `σ X (Y ⊗ Z)` is the
product of `σ X Y ⊗ 1` and the sign operator of the outer factors (`assoc_signOp_right`,
`assoc_signOp_left`). The changed symmetry is unitary (`changed_unitary`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- Scalar multiplication on the left factor passes out of a tensor product of morphisms. -/
theorem smul_tensorHom {W X Y Z : C} (c : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, tensorHom_def]

/-- Scalar multiplication on the right factor passes out of a tensor product of morphisms. -/
theorem tensorHom_smul {W X Y Z : C} (c : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, tensorHom_def]

/-- Tensoring with a difference on the right is the difference of tensor products. -/
theorem tensorHom_sub {W X Y Z : C} (f : W ⟶ X) (g h : Y ⟶ Z) :
    f ⊗ₘ (g - h) = f ⊗ₘ g - f ⊗ₘ h := by
  rw [sub_eq_add_neg, MonoidalPreadditive.tensor_add, ← neg_one_smul ℂ h, tensorHom_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Tensoring a difference on the left is the difference of tensor products. -/
theorem sub_tensorHom {W X Y Z : C} (f g : W ⟶ X) (h : Y ⟶ Z) :
    (f - g) ⊗ₘ h = f ⊗ₘ h - g ⊗ₘ h := by
  rw [sub_eq_add_neg, MonoidalPreadditive.add_tensor, ← neg_one_smul ℂ g, smul_tensorHom,
    neg_one_smul, ← sub_eq_add_neg]

/-- The monoidal dagger of a tensor product of morphisms is the tensor product of their daggers. -/
theorem adjoint_tensorHom (d : MonoidalDagger C) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    ← tensorHom_def']

namespace SymmetricSetting

variable [SymmetricCategory C] [RightRigidCategory C] {d : MonoidalDagger C}
  (S : SymmetricSetting d)

/-- The sign operator `1 − 2 (p_X ⊗ p_Y)`. -/
def signOp (X Y : C) : X ⊗ Y ⟶ X ⊗ Y := 𝟙 _ - (2 : ℂ) • (S.parity X ⊗ₘ S.parity Y)

/-- The tensor product of the parity morphisms of two objects is idempotent. -/
theorem pp_idem (X Y : C) :
    (S.parity X ⊗ₘ S.parity Y) ≫ (S.parity X ⊗ₘ S.parity Y) = S.parity X ⊗ₘ S.parity Y := by
  rw [tensorHom_comp_tensorHom, S.parity_idem, S.parity_idem]

/-- The sign operator composed with itself is the identity. -/
theorem signOp_sq (X Y : C) : S.signOp X Y ≫ S.signOp X Y = 𝟙 _ := by
  simp only [signOp, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Linear.smul_comp, Linear.comp_smul, S.pp_idem]
  module

/-- The sign operator is natural. -/
theorem signOp_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ S.signOp X' Y' = S.signOp X Y ≫ (f ⊗ₘ g) := by
  simp only [signOp, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp, Linear.comp_smul, Linear.smul_comp, tensorHom_comp_tensorHom,
    S.parity_natural]

/-- The sign operator commutes with the braiding. -/
theorem braiding_signOp (X Y : C) :
    (β_ X Y).hom ≫ S.signOp Y X = S.signOp X Y ≫ (β_ X Y).hom := by
  simp only [signOp, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp, Linear.comp_smul, Linear.smul_comp, BraidedCategory.braiding_naturality]

/-- The sign operator is self-adjoint. -/
theorem signOp_adjoint (X Y : C) : d.adjoint (S.signOp X Y) = S.signOp X Y := by
  rw [signOp, map_sub, d.adjoint_id, map_smulₛₗ, adjoint_tensorHom, S.parity_adjoint,
    S.parity_adjoint, map_ofNat]

/-- The associator conjugate of the sign operator of `X` with a product. -/
theorem assoc_signOp_right (X Y Z : C) :
    (α_ X Y Z).hom ≫ S.signOp X (Y ⊗ Z) ≫ (α_ X Y Z).inv =
      (S.signOp X Y ▷ Z) ≫ (𝟙 _ - (2 : ℂ) • ((S.parity X ⊗ₘ 𝟙 Y) ⊗ₘ S.parity Z)) := by
  have a : ∀ (f : X ⟶ X) (g : Y ⟶ Y) (h : Z ⟶ Z),
      (α_ X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (α_ X Y Z).inv = (f ⊗ₘ g) ⊗ₘ h := by
    intro f g h
    rw [associator_inv_naturality, Iso.hom_inv_id_assoc]
  simp only [signOp, S.parity_tensor, plus, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.id_comp, Category.comp_id, Linear.comp_smul, Linear.smul_comp, Iso.hom_inv_id,
    MonoidalPreadditive.tensor_add, tensorHom_sub, sub_tensorHom, Preadditive.comp_add, Preadditive.add_comp, a,
    ← tensorHom_id, tensorHom_comp_tensorHom, S.parity_idem, smul_tensorHom, id_tensorHom_id]
  module

/-- The associator conjugate of the sign operator of a product with `Z`. -/
theorem assoc_signOp_left (X Y Z : C) :
    (α_ X Y Z).inv ≫ S.signOp (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
      (X ◁ S.signOp Y Z) ≫ (𝟙 _ - (2 : ℂ) • (S.parity X ⊗ₘ (𝟙 Y ⊗ₘ S.parity Z))) := by
  have a : ∀ (f : X ⟶ X) (g : Y ⟶ Y) (h : Z ⟶ Z),
      (α_ X Y Z).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X Y Z).hom = f ⊗ₘ (g ⊗ₘ h) := by
    intro f g h
    rw [associator_naturality, Iso.inv_hom_id_assoc]
  simp only [signOp, S.parity_tensor, plus, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.id_comp, Category.comp_id, Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id,
    MonoidalPreadditive.add_tensor, tensorHom_sub, sub_tensorHom, Preadditive.comp_add, Preadditive.add_comp, a,
    ← id_tensorHom, tensorHom_comp_tensorHom, S.parity_idem, tensorHom_smul, id_tensorHom_id]
  module

/-- **The changed symmetry** `c' = c σ` Theorem 13.32. -/
def changedBraiding (X Y : C) : X ⊗ Y ≅ Y ⊗ X where
  hom := S.signOp X Y ≫ (β_ X Y).hom
  inv := (β_ X Y).inv ≫ S.signOp X Y
  hom_inv_id := by simp [S.signOp_sq]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (S.signOp X Y), S.signOp_sq, Category.id_comp,
      Iso.inv_hom_id]

/-- The changed braiding is natural on the right. -/
theorem changed_naturality_right (X : C) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ (S.changedBraiding X Z).hom = (S.changedBraiding X Y).hom ≫ f ▷ X := by
  simp only [changedBraiding]
  rw [← id_tensorHom, ← Category.assoc, S.signOp_natural, Category.assoc, id_tensorHom,
    BraidedCategory.braiding_naturality_right, Category.assoc]

/-- The changed braiding is natural on the left. -/
theorem changed_naturality_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    f ▷ Z ≫ (S.changedBraiding Y Z).hom = (S.changedBraiding X Z).hom ≫ Z ◁ f := by
  simp only [changedBraiding]
  rw [← tensorHom_id, ← Category.assoc, S.signOp_natural, Category.assoc, tensorHom_id,
    BraidedCategory.braiding_naturality_left, Category.assoc]

/-- The sign correction moves past the braiding on the right. -/
@[reassoc]
theorem move_right (X Y Z : C) :
    (𝟙 _ - (2 : ℂ) • ((S.parity X ⊗ₘ 𝟙 Y) ⊗ₘ S.parity Z)) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ S.signOp X Z := by
  have m : ((S.parity X ⊗ₘ 𝟙 Y) ⊗ₘ S.parity Z) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom =
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (S.parity X ⊗ₘ S.parity Z) := by
    calc ((S.parity X ⊗ₘ 𝟙 Y) ⊗ₘ S.parity Z) ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom
        = (((S.parity X ⊗ₘ 𝟙 Y) ≫ (β_ X Y).hom) ⊗ₘ (S.parity Z ≫ 𝟙 Z)) ≫ (α_ Y X Z).hom := by
          rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom]
      _ = (((β_ X Y).hom ≫ (𝟙 Y ⊗ₘ S.parity X)) ⊗ₘ (𝟙 Z ≫ S.parity Z)) ≫ (α_ Y X Z).hom := by
          rw [BraidedCategory.braiding_naturality, Category.comp_id, Category.id_comp]
      _ = ((β_ X Y).hom ⊗ₘ 𝟙 Z) ≫ ((𝟙 Y ⊗ₘ S.parity X) ⊗ₘ S.parity Z) ≫ (α_ Y X Z).hom := by
          rw [← tensorHom_comp_tensorHom, Category.assoc]
      _ = _ := by rw [associator_naturality, tensorHom_id, id_tensorHom]
  rw [signOp, Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, m]
  rw [show Y ◁ (𝟙 (X ⊗ Z) - (2 : ℂ) • (S.parity X ⊗ₘ S.parity Z)) =
      𝟙 _ - (2 : ℂ) • (Y ◁ (S.parity X ⊗ₘ S.parity Z)) by
    simp only [← id_tensorHom, tensorHom_sub, tensorHom_smul, id_tensorHom_id]]
  rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, Linear.comp_smul,
    Linear.comp_smul]

/-- The sign correction moves past the braiding on the left. -/
@[reassoc]
theorem move_left (X Y Z : C) :
    (𝟙 _ - (2 : ℂ) • (S.parity X ⊗ₘ (𝟙 Y ⊗ₘ S.parity Z))) ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ S.signOp X Z ▷ Y := by
  have m : (S.parity X ⊗ₘ (𝟙 Y ⊗ₘ S.parity Z)) ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (S.parity X ⊗ₘ S.parity Z) ▷ Y := by
    calc (S.parity X ⊗ₘ (𝟙 Y ⊗ₘ S.parity Z)) ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv
        = ((S.parity X ≫ 𝟙 X) ⊗ₘ ((𝟙 Y ⊗ₘ S.parity Z) ≫ (β_ Y Z).hom)) ≫ (α_ X Z Y).inv := by
          rw [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom]
      _ = ((𝟙 X ≫ S.parity X) ⊗ₘ ((β_ Y Z).hom ≫ (S.parity Z ⊗ₘ 𝟙 Y))) ≫ (α_ X Z Y).inv := by
          rw [BraidedCategory.braiding_naturality, Category.comp_id, Category.id_comp]
      _ = (𝟙 X ⊗ₘ (β_ Y Z).hom) ≫ (S.parity X ⊗ₘ (S.parity Z ⊗ₘ 𝟙 Y)) ≫ (α_ X Z Y).inv := by
          rw [← tensorHom_comp_tensorHom, Category.assoc]
      _ = _ := by rw [associator_inv_naturality, tensorHom_id, id_tensorHom]
  rw [signOp, Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, m]
  rw [show (𝟙 (X ⊗ Z) - (2 : ℂ) • (S.parity X ⊗ₘ S.parity Z)) ▷ Y =
      𝟙 _ - (2 : ℂ) • ((S.parity X ⊗ₘ S.parity Z) ▷ Y) by
    simp only [← tensorHom_id, sub_tensorHom, smul_tensorHom, id_tensorHom_id]]
  rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, Linear.comp_smul,
    Linear.comp_smul]

/-- The changed braiding satisfies the forward hexagon. -/
theorem changed_hexagon_forward (X Y Z : C) :
    (α_ X Y Z).hom ≫ (S.changedBraiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((S.changedBraiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (S.changedBraiding X Z).hom) := by
  simp only [changedBraiding, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  calc (α_ X Y Z).hom ≫ S.signOp X (Y ⊗ Z) ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom
      = ((α_ X Y Z).hom ≫ S.signOp X (Y ⊗ Z) ≫ (α_ X Y Z).inv) ≫
          ((α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [S.assoc_signOp_right, BraidedCategory.hexagon_forward]
        simp only [Category.assoc]
        rw [S.move_right_assoc]

/-- The changed braiding satisfies the reverse hexagon. -/
theorem changed_hexagon_reverse (X Y Z : C) :
    (α_ X Y Z).inv ≫ (S.changedBraiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (X ◁ (S.changedBraiding Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((S.changedBraiding X Z).hom ▷ Y) := by
  simp only [changedBraiding, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  calc (α_ X Y Z).inv ≫ S.signOp (X ⊗ Y) Z ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv
      = ((α_ X Y Z).inv ≫ S.signOp (X ⊗ Y) Z ≫ (α_ X Y Z).hom) ≫
          ((α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [S.assoc_signOp_left, BraidedCategory.hexagon_reverse]
        simp only [Category.assoc]
        rw [S.move_left_assoc]

/-- The changed braiding is symmetric. -/
theorem changed_symmetry (X Y : C) :
    (S.changedBraiding X Y).hom ≫ (S.changedBraiding Y X).hom = 𝟙 (X ⊗ Y) := by
  simp only [changedBraiding, Category.assoc]
  rw [← Category.assoc (β_ X Y).hom, S.braiding_signOp, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id, S.signOp_sq]

/-- The changed braiding is unitary. -/
theorem changed_unitary (X Y : C) :
    d.adjoint (S.changedBraiding X Y).hom = (S.changedBraiding X Y).inv := by
  simp only [changedBraiding, d.adjoint_comp, S.signOp_adjoint, S.unitary]

/-- The changed symmetry as a symmetric structure on the same monoidal category. -/
@[instance_reducible]
def changedSymmetric : SymmetricCategory C where
  braiding := S.changedBraiding
  braiding_naturality_right := S.changed_naturality_right
  braiding_naturality_left := S.changed_naturality_left
  hexagon_forward := S.changed_hexagon_forward
  hexagon_reverse := S.changed_hexagon_reverse
  symmetry := S.changed_symmetry

end SymmetricSetting

end SymPlGH.Tensor.Symmetry
