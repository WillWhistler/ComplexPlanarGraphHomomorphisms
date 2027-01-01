module

public import SymPlGH.Evaluation.Odd.Structure.OpenedReader
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Compressing a right multiplication to the range of a central projection

Lemma 13.19 (the opened readers `Σ_x R(h_x) ⊗ ρ_x`).

For a product `m` on `G` and an isometry `ι : K → G` whose range projection `P = ι ιᴴ` satisfies
`m (1 ⊗ P) = P m`, the compression `ιᴴ R(z) ι` of the right multiplication by `z` is the right
multiplication by `ιᴴ z` for the compressed product `ιᴴ m (ι ⊗ ι)` (`compress_rightMulM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix
open scoped Matrix Kronecker

variable {G K : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]

/-- The right multiplication by a vector, as `m (1 ⊗ z)`. -/
def insertRight (z : G → ℂ) : Matrix (G × G) G ℂ := Matrix.of fun ab c => if ab.1 = c then z ab.2 else 0

/-- A matrix tensored with a column. -/
def colTensor (A : Matrix G K ℂ) (z : G → ℂ) : Matrix (G × G) K ℂ := Matrix.of fun ab q => A ab.1 q * z ab.2

omit [Fintype K] [DecidableEq K] in
/-- The right multiplication matrix is the multiplication after inserting `z` on the right. -/
theorem rightMulM_eq_mul (m : Matrix G (G × G) ℂ) (z : G → ℂ) : rightMulM m z = m * insertRight z := by
  ext p q
  simp [rightMulM, insertRight, Matrix.mul_apply, Fintype.sum_prod_type]

omit [Fintype K] [DecidableEq K] in
/-- Inserting `z` on the right after `A` is the column tensor. -/
theorem insertRight_mul (z : G → ℂ) (A : Matrix G K ℂ) : insertRight z * A = colTensor A z := by
  ext ab q
  simp [insertRight, colTensor, Matrix.mul_apply, mul_comm]

omit [Fintype G] [DecidableEq G] in
/-- `A ⊗ₖ A` after inserting `w` is the column tensor with `A w`. -/
theorem kronecker_mul_insertRight (A : Matrix G K ℂ) (w : K → ℂ) :
    (A ⊗ₖ A) * insertRight w = colTensor A (A *ᵥ w) := by
  ext ⟨a, b⟩ q
  simp only [insertRight, colTensor, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.of_apply, Matrix.mulVec, dotProduct, mul_ite, mul_zero]
  rw [Finset.sum_eq_single q]
  · simp [Finset.mul_sum, mul_assoc]
  · intro c _ hc
    simp [hc]
  · simp

omit [Fintype K] [DecidableEq K] in
/-- A map on the left factor passes the right multiplication. -/
theorem kronecker_one_mul_insertRight (A : Matrix G G ℂ) (z : G → ℂ) :
    (A ⊗ₖ (1 : Matrix G G ℂ)) * insertRight z = insertRight z * A := by
  ext ⟨u, v⟩ w
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, insertRight, mul_comm]

/-- **A projection central on the left of the product commutes with right multiplications.** -/
theorem rightMulM_commute (m : Matrix G (G × G) ℂ) (P : Matrix G G ℂ)
    (central : m * (P ⊗ₖ (1 : Matrix G G ℂ)) = P * m) (z : G → ℂ) :
    P * rightMulM m z = rightMulM m z * P := by
  rw [rightMulM_eq_mul, ← Matrix.mul_assoc, ← central, Matrix.mul_assoc, kronecker_one_mul_insertRight,
    Matrix.mul_assoc]

omit [Fintype K] [DecidableEq K] in
/-- The column tensor with `B z` is `1 ⊗ₖ B` after the column tensor with `z`. -/
theorem colTensor_mulVec (A : Matrix G K ℂ) (B : Matrix G G ℂ) (z : G → ℂ) :
    colTensor A (B *ᵥ z) = ((1 : Matrix G G ℂ) ⊗ₖ B) * colTensor A z := by
  ext ⟨a, b⟩ q
  have hB : ∀ c d, ((1 : Matrix G G ℂ) ⊗ₖ B) (a, b) (c, d) = (if a = c then 1 else 0) * B b d := fun c d => by
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [hB, colTensor, Matrix.of_apply, Matrix.mulVec, dotProduct, ↓reduceIte, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

/-- **The compression of a right multiplication is the right multiplication by the compressed vector**,
when the range projection is central on the right of the product. -/
theorem compress_rightMulM (m : Matrix G (G × G) ℂ) (ι : Matrix G K ℂ) (iso : ιᴴ * ι = 1)
    (central : m * ((1 : Matrix G G ℂ) ⊗ₖ (ι * ιᴴ)) = ι * ιᴴ * m) (z : G → ℂ) :
    ιᴴ * rightMulM m z * ι = rightMulM (ιᴴ * m * (ι ⊗ₖ ι)) (ιᴴ *ᵥ z) := by
  have hP : ιᴴ * (ι * ιᴴ) = ιᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]
  have hv : ι *ᵥ (ιᴴ *ᵥ z) = (ι * ιᴴ) *ᵥ z := Matrix.mulVec_mulVec _ _ _
  calc ιᴴ * rightMulM m z * ι = ιᴴ * m * (insertRight z * ι) := by
        rw [rightMulM_eq_mul]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * (ι * ιᴴ) * m * colTensor ι z := by rw [insertRight_mul, hP]
    _ = ιᴴ * (m * ((1 : Matrix G G ℂ) ⊗ₖ (ι * ιᴴ))) * colTensor ι z := by
        rw [central]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * m * colTensor ι (ι *ᵥ (ιᴴ *ᵥ z)) := by
        rw [hv, colTensor_mulVec]; simp only [Matrix.mul_assoc]
    _ = rightMulM (ιᴴ * m * (ι ⊗ₖ ι)) (ιᴴ *ᵥ z) := by
        rw [rightMulM_eq_mul, ← kronecker_mul_insertRight]; simp only [Matrix.mul_assoc]

section Reindex

variable {A A' B B' KA KB : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B']

/-- **A compression read on relabelled coordinates** is the compression of the original map. -/
theorem compress_reindex (eA : A' ≃ A) (eB : B' ≃ B) (κA : Matrix A KA ℂ) (κB : Matrix B KB ℂ)
    (M : Matrix B A ℂ) :
    (κB.submatrix eB id)ᴴ * M.submatrix eB eA * κA.submatrix eA id = κBᴴ * M * κA := by
  rw [Matrix.conjTranspose_submatrix]
  change (κBᴴ).submatrix (Equiv.refl KB) eB * M.submatrix eB eA * κA.submatrix eA (Equiv.refl KA) = _
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl


/-- **Commutation with projections read on relabelled coordinates.** -/
theorem commute_reindex (eA : A' ≃ A) (eB : B' ≃ B) (PA : Matrix A A ℂ) (PB : Matrix B B ℂ) (M : Matrix B A ℂ)
    (h : PB * M = M * PA) :
    PB.submatrix eB eB * M.submatrix eB eA = M.submatrix eB eA * PA.submatrix eA eA := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]


/-- A map read through two isometries: `κ_B M κ_Aᴴ`. -/
def conjByKappa [Fintype KA] [Fintype KB] (κA : Matrix A KA ℂ) (κB : Matrix B KB ℂ) (M : Matrix KB KA ℂ) : Matrix B A ℂ := κB * M * κAᴴ

/-- Compressing the conjugate by the isometries returns the matrix. -/
theorem conjByKappa_compress [Fintype KA] [Fintype KB] [DecidableEq KA] [DecidableEq KB]
    (κA : Matrix A KA ℂ) (κB : Matrix B KB ℂ) (iA : κAᴴ * κA = 1) (iB : κBᴴ * κB = 1) (M : Matrix KB KA ℂ) :
    κBᴴ * conjByKappa κA κB M * κA = M := by
  unfold conjByKappa
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, iB, Matrix.one_mul, Matrix.mul_assoc, iA, Matrix.mul_one]

/-- The conjugate by the isometries is cut on both sides by their ranges. -/
theorem conjByKappa_twoSided [Fintype KA] [Fintype KB] [DecidableEq KA] [DecidableEq KB]
    (κA : Matrix A KA ℂ) (κB : Matrix B KB ℂ) (iA : κAᴴ * κA = 1) (iB : κBᴴ * κB = 1) (M : Matrix KB KA ℂ) :
    κB * κBᴴ * conjByKappa κA κB M = conjByKappa κA κB M * (κA * κAᴴ) := by
  unfold conjByKappa
  have l : κB * κBᴴ * (κB * M * κAᴴ) = κB * M * κAᴴ := by
    calc κB * κBᴴ * (κB * M * κAᴴ) = κB * (κBᴴ * κB) * M * κAᴴ := by simp only [Matrix.mul_assoc]
      _ = κB * M * κAᴴ := by rw [iB, Matrix.mul_one]
  have r : κB * M * κAᴴ * (κA * κAᴴ) = κB * M * κAᴴ := by
    calc κB * M * κAᴴ * (κA * κAᴴ) = κB * M * (κAᴴ * κA) * κAᴴ := by simp only [Matrix.mul_assoc]
      _ = κB * M * κAᴴ := by rw [iA, Matrix.mul_one]
  rw [l, r]

end Reindex

end SymPlGH.Evaluation.Odd.Structure
