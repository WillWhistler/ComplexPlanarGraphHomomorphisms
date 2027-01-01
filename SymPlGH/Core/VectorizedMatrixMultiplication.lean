module

public import SymPlGH.Core.Matrix.MatrixBlockCentreGram
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Matrix multiplication in column-row coordinates
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open Matrix
open scoped Matrix

variable {I : Type*} [DecidableEq I]

/-- Matrix-unit multiplication in the coordinates used by `Matrix.vec`. -/
def vecMatrixProduct : Matrix (I × I) ((I × I) × (I × I)) ℂ :=
  MatrixBlock.product.submatrix Prod.swap (fun p => (p.1.swap,p.2.swap))

theorem vecMatrixProduct_apply (out : I × I) (input : (I × I) × (I × I)) :
    vecMatrixProduct out input =
      if out.2 = input.1.2 ∧ input.1.1 = input.2.2 ∧ out.1 = input.2.1 then 1 else 0 := by
  rcases out with ⟨i,j⟩
  rcases input with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [vecMatrixProduct, Matrix.submatrix_apply, MatrixBlock.product, Matrix.of_apply,
    Prod.swap_prod_mk, Prod.mk.injEq]
  have tests : (a = d ∧ b = j ∧ c = i) ↔ (j = b ∧ a = d ∧ i = c) :=
    ⟨fun ⟨ad,bj,ci⟩ => ⟨bj.symm,ad,ci.symm⟩,fun ⟨jb,ad,ic⟩ => ⟨ad,jb.symm,ic.symm⟩⟩
  simp only [tests]

/-- The contraction of the two original host columns is exactly
the vectorization of their ordinary matrix product. -/
theorem vecMatrixProduct_mulVec [Fintype I] (A B : Matrix I I ℂ) :
    vecMatrixProduct *ᵥ (fun x => A.vec x.1 * B.vec x.2) = (A * B).vec := by
  funext ⟨o,p⟩
  change (∑ z, vecMatrixProduct (o,p) z * (A z.1.2 z.1.1 * B z.2.2 z.2.1)) =
    (A * B) p o
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, vecMatrixProduct_apply]
  have term (a b c d : I) :
      (if p = b ∧ a = d ∧ o = c then (1 : ℂ) else 0) * (A b a * B d c) =
        if p = b then if o = c then if a = d then A p a * B a o else 0 else 0 else 0 := by
    by_cases bp : p = b <;> by_cases co : o = c <;> by_cases da : a = d <;>
      simp [bp,co,da]
  have inner (a b c : I) :
      (∑ d : I, if p = b then if o = c then if a = d then A p a * B a o else 0 else 0 else 0) =
        if p = b then if o = c then A p a * B a o else 0 else 0 := by
    by_cases pb : p = b <;> by_cases oc : o = c <;> simp [pb,oc]
  have middle (a b : I) :
      (∑ c : I, if p = b then if o = c then A p a * B a o else 0 else 0) =
        if p = b then A p a * B a o else 0 := by
    by_cases pb : p = b <;> simp [pb]
  simp only [term,inner,middle,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

end SymPlGH
