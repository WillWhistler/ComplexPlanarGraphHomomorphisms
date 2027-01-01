module

public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The algebra of the points of an algebra object, and its minimal idempotents (Section 13)

Lemma 15.17 (the points of the opened code), Lemma 15.16 (a
code is spanned by its atoms).

For an associative unital product `m` with unit `η` on an object `A` of a linear monoidal category, the points
`𝟙 ⟶ A` form an algebra under `x * y := λ⁻¹ ≫ (x ⊗ y) ≫ m` (`PointAlg`). When this product is commutative and has no
nonzero square-zero point and the points form a finite-dimensional space, the points have minimal idempotents summing
to `η` (`exists_point_idempotents`, from `exists_minimal_idempotents`): the splits of the unit, the grade points of
a commutative code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S]

/-- The product of two points of an object with a product. -/
def ptMul {A : S} (m : A ⊗ A ⟶ A) (x y : 𝟙_ S ⟶ A) : 𝟙_ S ⟶ A := (λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y) ≫ m

section Laws

variable {A : S} {m : A ⊗ A ⟶ A} {η : 𝟙_ S ⟶ A}

/-- The point product of an associative multiplication is associative. -/
theorem ptMul_assoc (hassoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m) (x y z : 𝟙_ S ⟶ A) :
    ptMul m (ptMul m x y) z = ptMul m x (ptMul m y z) := by
  unfold ptMul
  have h1 : ((λ_ (𝟙_ S)).inv ⊗ₘ 𝟙 (𝟙_ S)) ≫ ((x ⊗ₘ y) ⊗ₘ z) = ((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y)) ⊗ₘ z := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (𝟙 (𝟙_ S) ⊗ₘ (λ_ (𝟙_ S)).inv) ≫ (x ⊗ₘ (y ⊗ₘ z)) = x ⊗ₘ ((λ_ (𝟙_ S)).inv ≫ (y ⊗ₘ z)) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have h3 : ((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y) ≫ m) ⊗ₘ z = (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y)) ⊗ₘ z) ≫ (m ▷ A) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
  have h4 : x ⊗ₘ ((λ_ (𝟙_ S)).inv ≫ (y ⊗ₘ z) ≫ m) = (x ⊗ₘ ((λ_ (𝟙_ S)).inv ≫ (y ⊗ₘ z))) ≫ (A ◁ m) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
  have key : ((λ_ (𝟙_ S)).inv ≫ (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y)) ⊗ₘ z)) ≫ (α_ A A A).hom =
      (λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ ((λ_ (𝟙_ S)).inv ≫ (y ⊗ₘ z))) := by
    rw [← h1, ← h2]
    simp only [Category.assoc, MonoidalCategory.associator_naturality]
    simp only [← Category.assoc]
    congr 1
    monoidal
  calc (λ_ (𝟙_ S)).inv ≫ (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y) ≫ m) ⊗ₘ z) ≫ m
      = ((λ_ (𝟙_ S)).inv ≫ (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y)) ⊗ₘ z)) ≫ ((m ▷ A) ≫ m) := by
        rw [h3]; simp only [Category.assoc]
    _ = ((λ_ (𝟙_ S)).inv ≫ (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y)) ⊗ₘ z)) ≫ ((α_ A A A).hom ≫ (A ◁ m) ≫ m) := by
        rw [hassoc]
    _ = (((λ_ (𝟙_ S)).inv ≫ (((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ y)) ⊗ₘ z)) ≫ (α_ A A A).hom) ≫ ((A ◁ m) ≫ m) := by
        simp only [Category.assoc]
    _ = ((λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ ((λ_ (𝟙_ S)).inv ≫ (y ⊗ₘ z)))) ≫ ((A ◁ m) ≫ m) := by rw [key]
    _ = (λ_ (𝟙_ S)).inv ≫ (x ⊗ₘ ((λ_ (𝟙_ S)).inv ≫ (y ⊗ₘ z) ≫ m)) ≫ m := by
        rw [h4]; simp only [Category.assoc]

/-- The unit is a left unit for the point product. -/
theorem ptMul_one_left (hunit : (λ_ A).inv ≫ (η ▷ A) ≫ m = 𝟙 A) (x : 𝟙_ S ⟶ A) : ptMul m η x = x := by
  unfold ptMul
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← Category.assoc (λ_ (𝟙_ S)).inv, ← leftUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [hunit, Category.comp_id]

/-- The unit is a right unit for the point product. -/
theorem ptMul_one_right (hunit : (ρ_ A).inv ≫ (A ◁ η) ≫ m = 𝟙 A) (x : 𝟙_ S ⟶ A) : ptMul m x η = x := by
  unfold ptMul
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.unitors_inv_equal]
  simp only [Category.assoc]
  rw [← Category.assoc (ρ_ (𝟙_ S)).inv, ← rightUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [hunit, Category.comp_id]

/-- The point product is additive in the first factor. -/
theorem ptMul_add_left (x y z : 𝟙_ S ⟶ A) : ptMul m (x + y) z = ptMul m x z + ptMul m y z := by
  unfold ptMul
  rw [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]

/-- The point product is additive in the second factor. -/
theorem ptMul_add_right (x y z : 𝟙_ S ⟶ A) : ptMul m x (y + z) = ptMul m x y + ptMul m x z := by
  unfold ptMul
  rw [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The point product is homogeneous in the first factor. -/
theorem ptMul_smul_left (c : ℂ) (x y : 𝟙_ S ⟶ A) : ptMul m (c • x) y = c • ptMul m x y := by
  unfold ptMul
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]

/-- The point product is homogeneous in the second factor. -/
theorem ptMul_smul_right (c : ℂ) (x y : 𝟙_ S ⟶ A) : ptMul m x (c • y) = c • ptMul m x y := by
  unfold ptMul
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]

/-- The point product with zero on the left is zero. -/
theorem ptMul_zero_left (y : 𝟙_ S ⟶ A) : ptMul m 0 y = 0 := by
  unfold ptMul
  rw [MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]

/-- The point product with zero on the right is zero. -/
theorem ptMul_zero_right (x : 𝟙_ S ⟶ A) : ptMul m x 0 = 0 := by
  unfold ptMul
  rw [MonoidalPreadditive.tensor_zero, Limits.zero_comp, Limits.comp_zero]

end Laws

/-- **The algebra of the points** of an object with an associative unital commutative product. -/
def PointAlg {A : S} (_m : A ⊗ A ⟶ A) (_η : 𝟙_ S ⟶ A) : Type v := 𝟙_ S ⟶ A

namespace PointAlg

variable {A : S} (m : A ⊗ A ⟶ A) (η : 𝟙_ S ⟶ A)

instance : AddCommGroup (PointAlg m η) := inferInstanceAs (AddCommGroup (𝟙_ S ⟶ A))

instance : Module ℂ (PointAlg m η) := inferInstanceAs (Module ℂ (𝟙_ S ⟶ A))

variable {m η}

/-- **The laws of the product on the points**: associative, unital on both sides, commutative. -/
structure Laws (m : A ⊗ A ⟶ A) (η : 𝟙_ S ⟶ A) : Prop where
  assoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m
  unitL : (λ_ A).inv ≫ (η ▷ A) ≫ m = 𝟙 A
  unitR : (ρ_ A).inv ≫ (A ◁ η) ≫ m = 𝟙 A
  comm : ∀ x y, ptMul m x y = ptMul m y x

variable [hL : Fact (Laws m η)]

/-- **The commutative ring of the points.** -/
instance commRing : CommRing (PointAlg m η) :=
  { (inferInstance : AddCommGroup (PointAlg m η)) with
    mul := fun x y => ptMul m x y
    one := η
    mul_assoc := ptMul_assoc hL.out.assoc
    one_mul := ptMul_one_left hL.out.unitL
    mul_one := ptMul_one_right hL.out.unitR
    left_distrib := ptMul_add_right
    right_distrib := ptMul_add_left
    zero_mul := ptMul_zero_left
    mul_zero := ptMul_zero_right
    mul_comm := hL.out.comm }

/-- The product of the point algebra is the point product. -/
theorem mul_def (x y : PointAlg m η) : x * y = ptMul m x y := rfl

/-- The unit of the point algebra is the unit. -/
theorem one_def : (1 : PointAlg m η) = η := rfl

/-- **The complex algebra of the points.** -/
instance algebra : Algebra ℂ (PointAlg m η) :=
  Algebra.ofModule (fun c x y => ptMul_smul_left c x y) (fun c x y => ptMul_smul_right c x y)

end PointAlg

end SymPlGH.Evaluation.Odd.Structure
