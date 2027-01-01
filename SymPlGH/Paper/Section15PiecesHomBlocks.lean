module

public import SymPlGH.Paper.Section15PiecesRegularCentre

/-!
# A projection onto the right module maps
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Kronecker Matrix

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- A matrix is linear for the right action in the passed coordinates. -/
def RightLinearBlocks (A : RegAlgebra Λ ℂ) (T : Matrix (Y × Λ) (Y × Λ) ℂ) : Prop :=
  ∀ z, T * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) =
    ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A z) * T

/-- Extend the values of the blocks at the unit by right linearity. -/
def extendBlocks (A : RegAlgebra Λ ℂ) :
    Module.End ℂ (Matrix (Y × Λ) (Y × Λ) ℂ) where
  toFun T := Matrix.of fun p q =>
    leftMulR A ((Matrix.of (fun i j => T (p.1,i) (q.1,j))) *ᵥ A.unit) p.2 q.2
  map_add' T U := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.of_apply, Matrix.add_apply, leftMulR, Matrix.mulVec, dotProduct, add_mul,
      Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.of_apply, Matrix.smul_apply, leftMulR, Matrix.mulVec, dotProduct,
      RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [mul_left_comm c, Finset.mul_sum]

omit [Fintype Y] [DecidableEq Y] in
theorem extendBlocks_apply (A : RegAlgebra Λ ℂ) (T : Matrix (Y × Λ) (Y × Λ) ℂ)
    (i j : Y) (a b : Λ) :
    extendBlocks A T (i,a) (j,b) =
      leftMulR A ((Matrix.of (fun x y => T (i,x) (j,y))) *ᵥ A.unit) a b := rfl

/-- The projection from all matrices to the space of right module maps from the
range of `G` to that of `E`. -/
def rightHomProj (A : RegAlgebra Λ ℂ) (G E : Matrix (Y × Λ) (Y × Λ) ℂ) :
    Module.End ℂ (Matrix (Y × Λ) (Y × Λ) ℂ) where
  toFun T := E * extendBlocks A T * G
  map_add' T U := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c T := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

omit [DecidableEq Y] in
theorem rightHomProj_apply (A : RegAlgebra Λ ℂ) (G E T : Matrix (Y × Λ) (Y × Λ) ℂ) :
    rightHomProj A G E T = E * extendBlocks A T * G := rfl

end SymPlGH.Paper.Section15Steps

