module

public import SymPlGH.Decision.Compile.Bal.Read
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Flat readings as matrices on finite types

See Section 43. The
reading of a map `f : X → Y` in a flat reading is a flat matrix of `osz Y` rows and `osz X`
columns; `matOf f` is it as a matrix on `Fin (osz Y) × Fin (osz X)`. Composition becomes the matrix
product (`matOf_comp`) and adjoints the conjugate transpose (`matOf_adjoint`); when the flat
projections are identities (the reference `ℂ`), tensor products become Kronecker products in
row-major order (`matOf_tensor`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open scoped Kronecker

/-- A flat matrix as a matrix of the given size. -/
def fm (r c : ℕ) (A : FM) : Matrix (Fin r) (Fin c) ℂ := fun i j => A i j

/-- The matrix of a flat product is the product of the matrices. -/
theorem fm_fmul (r n c : ℕ) (A B : FM) : fm r c (fmul r n c A B) = fm r n A * fm n c B := by
  ext i j
  simp only [fm, fmul, i.isLt, j.isLt, and_self, ite_true, Matrix.mul_apply]
  rw [Finset.sum_range (fun k => A i k * B k j)]

/-- The matrix of a flat Kronecker product is the reindexed Kronecker product of the matrices. -/
theorem fm_fkron (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) :
    fm (r₁ * r₂) (c₁ * c₂) (fkron r₁ c₁ r₂ c₂ A B) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (fm r₁ c₁ A ⊗ₖ fm r₂ c₂ B) := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [fm, fkron, hi, hj, and_self, ite_true, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [kroneckerMap_apply]
  simp [finProdFinEquiv_symm_apply, fm, Fin.coe_divNat, Fin.coe_modNat]

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {d : MonoidalDagger C} (r : FlatCat d)

/-- The reading of a map as a matrix: `osz Y` rows, `osz X` columns. -/
def matOf {X Y : C} (f : X ⟶ Y) : Matrix (Fin (r.osz Y)) (Fin (r.osz X)) ℂ :=
  fm (r.osz Y) (r.osz X) (r.read f)

/-- The matrix of a composite is the product of the matrices in reverse order. -/
theorem matOf_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matOf r (f ≫ g) = matOf r g * matOf r f := by
  simp only [matOf, r.read_comp, mL]
  exact fm_fmul _ _ _ _ _

/-- The matrix of zero is zero. -/
theorem matOf_zero {X Y : C} : matOf r (0 : X ⟶ Y) = 0 := by
  ext i j; simp [matOf, fm]

/-- The size of a tensor of objects is the product of the sizes. -/
theorem osz_tensor (X Y : C) : r.osz (X ⊗ Y) = r.osz X * r.osz Y := by
  simp only [FlatCat.osz, r.ol_tensor, szL_append]

/-- With identity flat projections (the reference `ℂ`), tensor products are Kronecker products in
row-major order. -/
theorem matOf_tensor (hfP : ∀ l, r.fP l = fid (szL r.dim l)) {X Y X' Y' : C} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    matOf r (f ⊗ₘ g) = Matrix.reindex (finCongr (osz_tensor r Y Y').symm)
      (finCongr (osz_tensor r X X').symm)
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (matOf r f ⊗ₖ matOf r g)) := by
  have key : r.read (f ⊗ₘ g) = fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g) := by
    rw [r.read_tensor, hfP, mL, kL]
    have hb := boxed_fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f) (r.read g)
    rw [← szL_append, ← szL_append] at hb
    rw [fmul_fid_left hb]
  ext i j
  have e := congrFun (congrFun (fm_fkron (r.osz Y) (r.osz X) (r.osz Y') (r.osz X') (r.read f)
    (r.read g)) (Fin.cast (osz_tensor r Y Y') i)) (Fin.cast (osz_tensor r X X') j)
  simp only [fm] at e
  simp only [matOf, fm, key, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
    finCongr_apply]
  exact e

end SymPlGH.Decision.Even
