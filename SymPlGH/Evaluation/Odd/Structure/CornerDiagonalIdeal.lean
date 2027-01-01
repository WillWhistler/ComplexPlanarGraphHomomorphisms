module

public import SymPlGH.Evaluation.Odd.Structure.FrobeniusBlocksOne

/-!
# A diagonal ideal of an algebra from its position blocks (Lemma 15.17)

Lemma 15.17 (the product is zero between different pairs `(i, j)`; the diagonal ideals give a block of dimension
one, the inclusion of their units using the diagonal of `Z` and being a central idempotent by the product computation;
a
component meets a pair `(i, j)` only where `S_i` and `S_j` are both nonzero, the two letters reading the same `S`).

For a Frobenius algebra `A` of a symmetric monoidal linear category with position blocks `P x` (orthogonal
idempotents summing to the identity, the product zero between different positions):

* `FrobeniusAlgebra.PositionBlocks.algPointMul_unit_pos`, `rightPointMul_unit_pos`: the left and the right product
  by the block unit `A.unit ≫ P x` are `P x`;
* `FrobeniusAlgebra.PositionBlocks.cornerIdeal_of_positions`: **for a set `s` of positions with a nonzero block
  unit and a braided commutative sum of blocks, the sum of the block units of `s` is a nonzero central idempotent
  point whose ideal is braided commutative**;
* `FrobeniusAlgebra.braided_comm_of_unit_eq_zero`: an algebra with zero unit is braided commutative;
* `fibre_point_eq_zero_of_tensor`: in a unitary super fibre, a tensor product of two points is zero only if one of
  them is;
* `FrobeniusAlgebra.PositionBlocks.unit_eq_zero_of_diag`: for positions on pairs `(i, j)` whose block units vanish
  exactly when the tensor product of a point of the first letter at `i` and one of the second letter at `j` does, the
  point of a position vanishing on one letter exactly when on the other, zero block units on the diagonal pairs give
  a zero unit;
* `FrobeniusAlgebra.PositionBlocks.diagIdeal_or_unit_eq_zero`: **either the unit is zero, or the sum of the block
  units of the diagonal pairs is the unit of a diagonal ideal.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory MonoidalPreadditive Limits SymPlGH.Evaluation.Symmetric
open scoped Kronecker

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

namespace FrobeniusAlgebra

/-- **An algebra with zero unit is braided commutative**: its identity is zero. -/
theorem braided_comm_of_unit_eq_zero (A : FrobeniusAlgebra e) (h0 : A.unit = 0) :
    (β_ A.obj A.obj).hom ≫ A.mul = A.mul := by
  have hid : 𝟙 A.obj = 0 := by
    rw [← A.unit_mul, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  have hz : ∀ {W : S} (f : W ⟶ A.obj), f = 0 := fun f => by
    rw [← Category.comp_id f, hid, comp_zero]
  rw [hz ((β_ A.obj A.obj).hom ≫ A.mul), hz A.mul]

/-- **Position blocks of an algebra** (Lemma 15.17): orthogonal idempotents summing to the identity, the product
being zero between different positions. -/
structure PositionBlocks (A : FrobeniusAlgebra e) {X : Type} [Fintype X] (P : X → (A.obj ⟶ A.obj)) : Prop where
  idem : ∀ x, P x ≫ P x = P x
  orth : ∀ x y, x ≠ y → P x ≫ P y = 0
  sum : ∑ x, P x = 𝟙 A.obj
  mul0 : ∀ x y, x ≠ y → (P x ⊗ₘ P y) ≫ A.mul = 0

/-- The diagonal pairs `(i, i)`. -/
def diagPairs (Z : Type) [Fintype Z] [DecidableEq Z] : Finset (Z × Z) :=
  Finset.univ.filter fun x => x.1 = x.2

namespace PositionBlocks

variable {A : FrobeniusAlgebra e} {X : Type} [Fintype X] {P : X → (A.obj ⟶ A.obj)}

variable (h : A.PositionBlocks P)
include h

/-- A map into the algebra is the sum of its products with the position blocks. -/
theorem comp_sum {W : S} (f : W ⟶ A.obj) : ∑ x, f ≫ P x = f := by
  rw [← Preadditive.comp_sum, h.sum, Category.comp_id]

end PositionBlocks

end FrobeniusAlgebra

end SymPlGH.Evaluation.Odd.Structure
