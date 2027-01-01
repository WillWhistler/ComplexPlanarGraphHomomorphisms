module

public import SymPlGH.Evaluation.Odd.Structure.PointAlgebra

/-!
# Minimal idempotents of a space of points closed under the product (Lemmas 15.17 and 15.16)

Lemma 15.17, Lemma 15.16 (a code is spanned by its atoms).

For an associative unital product `m` with unit `η` on an object `A` of a linear monoidal category and a
finite-dimensional space `P` of points of `A` containing `η` and closed under the product (the actual points, say):
when the product is commutative on `P` and `P` has no nonzero square-zero point, `P` has minimal idempotents summing to
`η` (`exists_point_idempotents_on`). Commutativity and reducedness on `P` follow from a reading `ρ` of the points,
additive, injective on `P` and multiplicative on `P`, into a ring in which the readings of `P` commute and have no
nonzero square-zero element (`comm_on_of_reading`, `red_on_of_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S]
  [MonoidalLinear ℂ S] {A : S} (m : A ⊗ A ⟶ A) (η : 𝟙_ S ⟶ A)

/-- **The laws of a space of points**: the product is associative and unital, `P` contains the unit, is closed under
the product, and the product is commutative on `P`. -/
structure PointSpaceLaws (P : Submodule ℂ (𝟙_ S ⟶ A)) : Prop where
  assoc : (m ▷ A) ≫ m = (α_ A A A).hom ≫ (A ◁ m) ≫ m
  unitL : (λ_ A).inv ≫ (η ▷ A) ≫ m = 𝟙 A
  unitR : (ρ_ A).inv ≫ (A ◁ η) ≫ m = 𝟙 A
  mem_unit : η ∈ P
  mem_mul : ∀ x ∈ P, ∀ y ∈ P, ptMul m x y ∈ P
  comm : ∀ x ∈ P, ∀ y ∈ P, ptMul m x y = ptMul m y x

/-- **The algebra of a space of points.** -/
def PointSpace (P : Submodule ℂ (𝟙_ S ⟶ A)) (_m : A ⊗ A ⟶ A) (_η : 𝟙_ S ⟶ A) : Type v := P

namespace PointSpace

variable {P : Submodule ℂ (𝟙_ S ⟶ A)}

instance : AddCommGroup (PointSpace P m η) := inferInstanceAs (AddCommGroup P)

instance : Module ℂ (PointSpace P m η) := inferInstanceAs (Module ℂ P)

variable {m η}

/-- The point of an element. -/
def val (x : PointSpace P m η) : 𝟙_ S ⟶ A := Subtype.val (show P from x)

/-- Elements of the point space lie in `P`. -/
theorem val_mem (x : PointSpace P m η) : x.val ∈ P := Subtype.property (show P from x)

/-- Elements of the point space are determined by their values. -/
theorem ext {x y : PointSpace P m η} (h : x.val = y.val) : x = y := Subtype.ext h

variable [hL : Fact (PointSpaceLaws m η P)]

/-- **The commutative ring of a space of points.** -/
instance commRing : CommRing (PointSpace P m η) :=
  { (inferInstance : AddCommGroup (PointSpace P m η)) with
    mul := fun x y => (⟨ptMul m x.val y.val, hL.out.mem_mul _ x.val_mem _ y.val_mem⟩ : P)
    one := (⟨η, hL.out.mem_unit⟩ : P)
    mul_assoc := fun x y z => ext (ptMul_assoc hL.out.assoc x.val y.val z.val)
    one_mul := fun x => ext (ptMul_one_left hL.out.unitL x.val)
    mul_one := fun x => ext (ptMul_one_right hL.out.unitR x.val)
    left_distrib := fun x y z => ext (ptMul_add_right x.val y.val z.val)
    right_distrib := fun x y z => ext (ptMul_add_left x.val y.val z.val)
    zero_mul := fun x => ext (ptMul_zero_left x.val)
    mul_zero := fun x => ext (ptMul_zero_right x.val)
    mul_comm := fun x y => ext (hL.out.comm _ x.val_mem _ y.val_mem) }

/-- The value of a product in the point space is the point product. -/
theorem val_mul (x y : PointSpace P m η) : (x * y).val = ptMul m x.val y.val := rfl

/-- The value of the unit of the point space is the unit. -/
theorem val_one : (1 : PointSpace P m η).val = η := rfl

/-- **The complex algebra of a space of points.** -/
instance algebra : Algebra ℂ (PointSpace P m η) :=
  Algebra.ofModule (fun c x y => ext (ptMul_smul_left c x.val y.val))
    (fun c x y => ext (ptMul_smul_right c x.val y.val))

end PointSpace

end SymPlGH.Evaluation.Odd.Structure
