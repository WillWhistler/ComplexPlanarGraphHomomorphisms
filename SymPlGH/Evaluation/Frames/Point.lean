module

public import SymPlGH.Evaluation.Frames.Projections

/-!
# The copy of a code and the point lemma

See Section 13. A code on a finite set `X` has orthonormal basis
`e_i`, product `μ(e_i ⊗ e_j) = [i = j] e_i`, unit `η = ∑ e_i`, coproduct
`Δ = μ*` and `Ω = Δ η`. In coordinates `Δ` is `copyMatrix`, `Δ μ` is
`diagonalProjection` and vectors on two legs are `tensorVec`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Matrix Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The unit `η` of the code. -/
def eta (X : Type) : X → ℂ := fun _ => 1

/-- The tensor product of two vectors. -/
def tensorVec (u : X → ℂ) (v : Y → ℂ) : X × Y → ℂ := fun ij => u ij.1 * v ij.2

/-- The coproduct `Δ e_i = e_i ⊗ e_i`. -/
def copyMatrix (X : Type) [DecidableEq X] : Matrix (X × X) X ℂ :=
  fun kl i => if kl.1 = i ∧ kl.2 = i then 1 else 0

/-- `Δ μ`, the projection onto the diagonal. -/
def diagonalProjection (X : Type) [Fintype X] [DecidableEq X] : Matrix (X × X) (X × X) ℂ :=
  copyMatrix X * (copyMatrix X)ᴴ

omit [DecidableEq X] [DecidableEq Y] in
/-- A Kronecker product applied to a tensor product of vectors is the tensor product of the images. -/
theorem kronecker_mulVec_tensorVec (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) (u : X → ℂ) (v : Y → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorVec u v = tensorVec (A *ᵥ u) (B *ᵥ v) := by
  funext ij
  simp only [mulVec, dotProduct, tensorVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype X] [Fintype Y] in
/-- The tensor product of the basis vectors at `p` and `q` is the basis vector at `(p, q)`. -/
theorem tensorVec_single (p : X) (q : Y) :
    tensorVec (Pi.single p (1 : ℂ)) (Pi.single q 1) = Pi.single (p, q) 1 := by
  funext ij
  rcases ij with ⟨i, j⟩
  by_cases hi : i = p <;> by_cases hj : j = q <;> simp [tensorVec, hi, hj]

/-- A double sum of `f x y` restricted to `x = i ∧ y = j` is `f i j`. -/
theorem sum_sum_ite_and (f : X → X → ℂ) (i j : X) :
    (∑ x, ∑ y, if x = i ∧ y = j then f x y else 0) = f i j := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The copy matrix is an isometry. -/
theorem copyMatrix_isometry : (copyMatrix X)ᴴ * copyMatrix X = 1 := by
  funext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, copyMatrix, Fintype.sum_prod_type, Matrix.one_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [sum_sum_ite_and (fun x y => if x = j ∧ y = j then (1 : ℂ) else 0)]
  by_cases h : i = j <;> simp [h]

/-- The projection onto the diagonal pairs is an orthogonal projection. -/
theorem diagonalProjection_isOrthProjection : IsOrthProjection (diagonalProjection X) := by
  refine ⟨?_, ?_⟩
  · simp only [diagonalProjection]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (copyMatrix X)ᴴ, copyMatrix_isometry, Matrix.one_mul]
  · simp [diagonalProjection]

/-- The copy matrix sends `eta X` to the indicator of the diagonal pairs. -/
theorem copyMatrix_mulVec_eta : copyMatrix X *ᵥ eta X = fun kl => if kl.1 = kl.2 then 1 else 0 := by
  funext kl
  rcases kl with ⟨k, l⟩
  by_cases h : k = l
  · subst h; simp [mulVec, dotProduct, copyMatrix, eta]
  · simp [mulVec, dotProduct, copyMatrix, eta, h]
    intro x; exact h x.symm

/-- The copy matrix sends the basis vector at `p` to that at `(p, p)`. -/
theorem copyMatrix_mulVec_single (p : X) :
    copyMatrix X *ᵥ Pi.single p 1 = Pi.single (p, p) 1 := by
  funext kl
  rcases kl with ⟨k, l⟩
  simp only [mulVec, dotProduct, copyMatrix, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Prod.mk.injEq, ↓reduceIte]

/-- The adjoint copy matrix sends the basis vector at `(p, p)` to that at `p`. -/
theorem copyMatrix_conjTranspose_mulVec_single (p : X) :
    (copyMatrix X)ᴴ *ᵥ Pi.single (p, p) 1 = Pi.single p 1 := by
  rw [← copyMatrix_mulVec_single, mulVec_mulVec, copyMatrix_isometry, one_mulVec]

/-- The diagonal projection fixes the basis vector at `(p, p)`. -/
theorem diagonalProjection_mulVec_single (p : X) :
    diagonalProjection X *ᵥ Pi.single (p, p) 1 = Pi.single (p, p) 1 := by
  rw [diagonalProjection, ← mulVec_mulVec, copyMatrix_conjTranspose_mulVec_single,
    copyMatrix_mulVec_single]

omit [Fintype X] [DecidableEq X] in
/-- The tensor square of `eta X` is `eta (X × X)`. -/
theorem eta_tensor_eta : tensorVec (eta X) (eta X) = eta (X × X) := by
  funext ij; simp [tensorVec, eta]

/-- The diagonal projection of `eta (X × X)` is the copy of `eta X`. -/
theorem diagonalProjection_mulVec_eta :
    diagonalProjection X *ᵥ eta (X × X) = copyMatrix X *ᵥ eta X := by
  rw [diagonalProjection, ← mulVec_mulVec]
  congr 1
  funext i
  simp only [mulVec, dotProduct, conjTranspose_apply, copyMatrix, eta, Fintype.sum_prod_type, mul_one,
    apply_ite star, star_one, star_zero]
  exact sum_sum_ite_and (fun _ _ => (1 : ℂ)) i i

/-- **Point lemma** (Lemma 13.14): an orthogonal projection on a code fixing
`η` and one basis vector is the identity, when the positive powers of the
compression of `P ⊗ P` by `Δμ` are available. -/
theorem point_lemma_core {P : Matrix X X ℂ} (hP : IsOrthProjection P) (unit : P *ᵥ eta X = eta X)
    (p : X) (point : P *ᵥ Pi.single p 1 = Pi.single p 1)
    (finite : FinitePowerRays ((P ⊗ₖ P) * diagonalProjection X * (P ⊗ₖ P))) : P = 1 := by
  have hPP := hP.kronecker hP
  have fixed : (P ⊗ₖ P) *ᵥ Pi.single (p, p) 1 = Pi.single (p, p) 1 := by
    rw [← tensorVec_single, kronecker_mulVec_tensorVec, point]
  have nonzero : (Pi.single (p, p) 1 : X × X → ℂ) ≠ 0 := by
    intro h
    have := congrFun h (p, p)
    simp at this
  have commute := commute_of_common_fixed hPP diagonalProjection_isOrthProjection finite nonzero fixed
    (diagonalProjection_mulVec_single p)
  have omega : (P ⊗ₖ P) *ᵥ (copyMatrix X *ᵥ eta X) = copyMatrix X *ᵥ eta X := by
    rw [← diagonalProjection_mulVec_eta, mulVec_mulVec, commute, ← mulVec_mulVec, ← eta_tensor_eta,
      kronecker_mulVec_tensorVec, unit]
  have gram : P * Pᵀ = 1 := by
    funext a b
    have entry := congrFun omega (a, b)
    rw [copyMatrix_mulVec_eta] at entry
    simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, mul_ite, mul_one,
      mul_zero] at entry
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at entry
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply]
    rw [← entry]
  calc P = P * (P * Pᵀ) := by rw [gram, Matrix.mul_one]
    _ = P * Pᵀ := by rw [← Matrix.mul_assoc, hP.idempotent]
    _ = 1 := gram

end SymPlGH.Evaluation.Frames
