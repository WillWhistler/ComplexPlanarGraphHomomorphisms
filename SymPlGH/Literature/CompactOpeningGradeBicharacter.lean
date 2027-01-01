module

public import SymPlGH.Literature.CompactOpeningStructuralPointed

/-!
# The bicharacter of the structural grade blocks

The two braiding hexagons multiply scalar monodromies on tensor
products. Live homogeneous witnesses detect their scalars, giving
symmetry and the bicharacter laws of Lemma 17.16.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- The hexagons multiply scalar double braids when tensoring the first argument. -/
theorem scalar_monodromy_tensor_left {X Y Z : C} {a b : ℂ}
    (xz : (β_ X Z).hom ≫ (β_ Z X).hom = a • 𝟙 (X ⊗ Z))
    (yz : (β_ Y Z).hom ≫ (β_ Z Y).hom = b • 𝟙 (Y ⊗ Z)) :
    (β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom = (a * b) • 𝟙 ((X ⊗ Y) ⊗ Z) := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, xz, MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, yz, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Scalar monodromies in opposite orders agree on a live tensor product. -/
theorem scalar_monodromy_symmetric {X Y : C} {a b : ℂ} (live : 𝟙 (X ⊗ Y) ≠ 0)
    (xy : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y))
    (yx : (β_ Y X).hom ≫ (β_ X Y).hom = b • 𝟙 (Y ⊗ X)) : a = b := by
  have braidLive : (β_ X Y).hom ≠ 0 := fun zero => live (by
    simpa only [zero, Limits.zero_comp] using (β_ X Y).hom_inv_id.symm)
  have eq : ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (β_ X Y).hom =
      (β_ X Y).hom ≫ ((β_ Y X).hom ≫ (β_ X Y).hom) := Category.assoc _ _ _
  rw [xy, yx, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at eq
  exact smul_left_injective ℂ braidLive eq

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A scalar double braid on a live object has a nonzero coefficient. -/
theorem scalar_monodromy_ne_zero {X Y : C} {a : ℂ} (live : 𝟙 (X ⊗ Y) ≠ 0)
    (xy : (β_ X Y).hom ≫ (β_ Y X).hom = a • 𝟙 (X ⊗ Y)) : a ≠ 0 := by
  intro zero
  let iso := β_ X Y ≪≫ β_ Y X
  have h : iso.hom = 0 := by
    change (β_ X Y).hom ≫ (β_ Y X).hom = 0
    simpa only [zero, zero_smul] using xy
  exact live (by simpa only [h, Limits.zero_comp] using iso.hom_inv_id.symm)

/-- The symmetric complex bicharacter laws, with nonzero values. -/
structure SymmetricBicharacter {Γ : Type w} [Group Γ] (phase : Γ → Γ → ℂ) : Prop where
  ne_zero : ∀ a b, phase a b ≠ 0
  symmetric : ∀ a b, phase a b = phase b a
  one_left : ∀ b, phase 1 b = 1
  mul_left : ∀ a b c, phase (a * b) c = phase a c * phase b c

namespace SymmetricBicharacter

variable {Γ : Type w} [Group Γ] {phase : Γ → Γ → ℂ} (z : SymmetricBicharacter phase)

include z in
/-- The grade bicharacter is one when its second argument is the unit. -/
theorem one_right (a : Γ) : phase a 1 = 1 := (z.symmetric a 1).trans (z.one_left a)

include z in
/-- The grade bicharacter is multiplicative in its second argument. -/
theorem mul_right (a b c : Γ) : phase a (b * c) = phase a b * phase a c := by
  rw [z.symmetric a (b * c), z.mul_left b c a, z.symmetric b a, z.symmetric c a]

/-- The bicharacter valued in the multiplicative group of nonzero complex numbers. -/
noncomputable def toMonoidHom : Γ →* (Γ →* ℂˣ) where
  toFun a :=
    { toFun := fun b => Units.mk0 (phase a b) (z.ne_zero a b)
      map_one' := by
        apply Units.ext
        exact z.one_right a
      map_mul' b c := by
        apply Units.ext
        exact z.mul_right a b c }
  map_one' := by
    apply MonoidHom.ext
    intro b
    apply Units.ext
    exact z.one_left b
  map_mul' a b := by
    apply MonoidHom.ext
    intro c
    apply Units.ext
    exact z.mul_left a b c

end SymmetricBicharacter

namespace StructuralGrading.Balanced

variable [LeftRigidCategory C] {Γ : Type w} [Group Γ] {G : StructuralGrading C Γ} (T : G.Balanced)

end StructuralGrading.Balanced
end SymPlGH.CompactOpening
