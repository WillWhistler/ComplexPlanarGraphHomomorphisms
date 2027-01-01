module

public import SymPlGH.Evaluation.Odd.Record.Completion

/-!
# The node rules of the reference tree as composites

Lemma 13.25 (the composition rule: split by `δ`, feed the second branch to the first
map; the left factor multiplied in by `m`). The maps of the reference tree are composites of the
maps they are built from, of the product `m`, the unit `η` and identities, by matrix products,
tensor products with identities and the reassociation of factors. These are the forms in which a
calculus of intertwined maps, closed under products and tensor products, applies to the node rules.

* `atUnit_eq_mul`: reading at the unit is the composite with `η ⊗ I`.
* `leftExtend_eq_mul`: multiplying the left factor in is `(m ⊗ I)(I ⊗ X)`.
* `compNode_eq_mul`: the composition rule is `Z (I ⊗ atUnit X)`.
* `tensorConj_eq_mul`: the second branch carried past `F(Y)` is
  `((atUnit Z) c_Y^{-1} ⊗ I)(I ⊗ atUnit X)(c_Y ⊗ I)`; with `leftExtend_eq_mul` this is the tensor
  rule.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker BigOperators

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {Y V W : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The unit inserted in the first factor: `η ⊗ I : Λ → Λ × Λ`. -/
def insertUnitLeft (A : RegAlgebra Λ 𝕜) : Matrix (Λ × Λ) Λ 𝕜 :=
  Matrix.of fun p b => A.unit p.1 * (if p.2 = b then 1 else 0)

omit [Fintype V] [DecidableEq V] in
/-- The unit reading of `X` is `X` times the unit insertion tensored with the identity. -/
theorem atUnit_eq_mul (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    atUnit A X = X * (insertUnitLeft A ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
  ext p ⟨b, y⟩
  simp only [atUnit, insertUnitLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

omit [Fintype Y] [DecidableEq Y] in
/-- The left extension of `X` is the regular product times `1 ⊗ X`, reindexed. -/
theorem leftExtend_eq_mul (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜) :
    leftExtend A X = (A.mul ⊗ₖ (1 : Matrix V V 𝕜)) *
      ((1 : Matrix Λ Λ 𝕜) ⊗ₖ X).submatrix (Equiv.prodAssoc Λ Λ V) (Equiv.prodAssoc Λ Λ Y) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  simp [leftExtend, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

omit [Fintype Y] [DecidableEq Y] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The node composite of `Z` and `X` is `Z` times `1 ⊗` the unit reading of `X`, reindexed. -/
theorem compNode_eq_mul (A : RegAlgebra Λ 𝕜) (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A Z X = Z *
      ((1 : Matrix Λ Λ 𝕜) ⊗ₖ atUnit A X).submatrix (Equiv.prodAssoc Λ Λ V) (Equiv.prodAssoc Λ Λ Y) := by
  ext p ⟨⟨a, b⟩, y⟩
  simp [compNode, atUnit, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

variable {Y' V' : Type} [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V']

omit [Fintype V] [DecidableEq V] in
/-- The tensor conjugation of `Z` and `X` through a passage is a product of matrices. -/
theorem tensorConj_eq_mul (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConj A PY Z X =
      ((atUnit A Z * PY.cinv) ⊗ₖ (1 : Matrix V' V' 𝕜)).submatrix (Equiv.prodAssoc Λ V V').symm
          (Equiv.prodAssoc Y Λ V').symm *
        ((1 : Matrix Y Y 𝕜) ⊗ₖ atUnit A X) *
        (PY.c ⊗ₖ (1 : Matrix Y' Y' 𝕜)).submatrix (Equiv.prodAssoc Y Λ Y').symm
          (Equiv.prodAssoc Λ Y Y').symm := by
  ext ⟨i, v, v'⟩ ⟨a, y, y'⟩
  simp only [tensorConj, Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  simp only [Finset.sum_mul]

end SymPlGH.Evaluation.Odd.Record
