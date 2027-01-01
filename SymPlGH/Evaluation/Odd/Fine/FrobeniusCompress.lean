module

public import SymPlGH.Evaluation.Odd.Fine.RegularStandard
public import SymPlGH.Core.MixedMatrixWord

/-!
# Multiplications in a matrix algebra are bimodule maps; compression of a Frobenius algebra

Lemma 15.17 and Section 44 (one corner per component).

* For an associative product `m` (`assoc_apply`): the product commutes with the right
  multiplications on the second factor, `m (I ⊗ R_b) = R_b m` (`mul_one_kron_frobRight`), and is
  balanced, `m (R_b ⊗ I) = m (I ⊗ L_b)` (`mul_frobRight_kron_one`).
* **Compression** (`compress_specialDaggerFrobenius`): if `N` is a special dagger Frobenius
  product with unit `u`, `W` an isometry, and the range projection `P = W Wᴴ` passes the product on
  both factors, `N (P ⊗ I) = P N = N (I ⊗ P)`, then `Wᴴ N (W ⊗ W)` is a special dagger Frobenius
  product with unit `Wᴴ u`: the corner `P N P` of the algebra.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition OrderedCoordinateMatrix
open scoped Kronecker

section Assoc

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ}

/-- Associativity of a matrix product, entrywise. -/
theorem assoc_apply (assoc : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m)) (i a b d : X) :
    ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d) := by
  have h := congrFun (congrFun assoc i) (a, (b, d))
  simp only [multiplyFirstPair, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, Equiv.prodAssoc_symm_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The product commutes with the right multiplications on its second factor.** -/
theorem mul_one_kron_frobRight (assoc : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m))
    (b : Matrix X Unit ℂ) :
    m * ((1 : Matrix X X ℂ) ⊗ₖ frobRight m b) = frobRight m b * m := by
  ext i ⟨a, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, frobRight, Matrix.of_apply]
  calc ∑ u, m i (a, u) * ∑ k, m u (c, k) * b k ()
      = ∑ k, (∑ u, m i (a, u) * m u (c, k)) * b k () := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k, (∑ t, m i (t, k) * m t (a, c)) * b k () := by
        simp only [assoc_apply assoc]
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The product is balanced**: `m (R_b ⊗ I) = m (I ⊗ L_b)`. -/
theorem mul_frobRight_kron_one (assoc : m * multiplyFirstPair m = m * ((1 : Matrix X X ℂ) ⊗ₖ m))
    (b : Matrix X Unit ℂ) :
    m * (frobRight m b ⊗ₖ (1 : Matrix X X ℂ)) =
      m * ((1 : Matrix X X ℂ) ⊗ₖ frobeniusLeftAction m b) := by
  ext i ⟨a, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, mul_one]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, frobRight, Matrix.of_apply,
    Structure.frobeniusLeftAction_apply]
  calc ∑ u, m i (u, c) * ∑ k, m u (a, k) * b k ()
      = ∑ k, (∑ u, m i (u, c) * m u (a, k)) * b k () := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k, (∑ t, m i (a, t) * m t (k, c)) * b k () := by
        simp only [assoc_apply assoc]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Assoc

section Compress

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Multiplying the first pair of a triple is `M ⊗ₖ 1` after reassociation. -/
theorem multiplyFirstPair_eq (M : Matrix X (X × X) ℂ) :
    multiplyFirstPair M = (M ⊗ₖ (1 : Matrix X X ℂ)) * (ofEquiv (Equiv.prodAssoc X X X))ᴴ := by
  unfold multiplyFirstPair
  rw [ofEquiv_adj, mul_ofEquiv]

/-- The associativity permutation is natural. -/
theorem kron_assoc_perm {X₁ X₂ X₃ Z₁ Z₂ Z₃ : Type} [Fintype Z₁] [Fintype Z₂] [Fintype Z₃]
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [DecidableEq X₁] [DecidableEq X₂] [DecidableEq X₃]
    [DecidableEq Z₁] [DecidableEq Z₂] [DecidableEq Z₃]
    (A : Matrix X₁ Z₁ ℂ) (B : Matrix X₂ Z₂ ℂ) (C : Matrix X₃ Z₃ ℂ) :
    ((A ⊗ₖ B) ⊗ₖ C) * (ofEquiv (Equiv.prodAssoc Z₁ Z₂ Z₃))ᴴ =
      (ofEquiv (Equiv.prodAssoc X₁ X₂ X₃))ᴴ * (A ⊗ₖ (B ⊗ₖ C)) := by
  rw [ofEquiv_adj, ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext ⟨⟨x₁, x₂⟩, x₃⟩ ⟨z₁, z₂, z₃⟩
  simp [kroneckerMap_apply, mul_assoc]

/-- `W ⊗ₖ W` applied to an inserted left unit is the inserted unit of `W v` followed by `W`. -/
theorem kron_insertLeftUnit (W : Matrix X Z ℂ) (v : Matrix Z Unit ℂ) :
    (W ⊗ₖ W) * insertLeftUnit v = insertLeftUnit (W * v) * W := by
  ext ⟨x, y⟩ z
  simp only [insertLeftUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `W ⊗ₖ W` applied to an inserted right unit is the inserted unit of `W v` followed by `W`. -/
theorem kron_insertRightUnit (W : Matrix X Z ℂ) (v : Matrix Z Unit ℂ) :
    (W ⊗ₖ W) * insertRightUnit v = insertRightUnit (W * v) * W := by
  ext ⟨x, y⟩ z
  simp only [insertRightUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, id, mul_ite, ite_mul, mul_zero, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `T ⊗ₖ 1` applied to the inserted left unit of `v` inserts the left unit of `T v`. -/
theorem kron_one_insertLeftUnit (T : Matrix X X ℂ) (v : Matrix X Unit ℂ) :
    (T ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit v = insertLeftUnit (T * v) := by
  ext ⟨x, y⟩ z
  simp [insertLeftUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- `1 ⊗ₖ T` applied to the inserted right unit of `v` inserts the right unit of `T v`. -/
theorem one_kron_insertRightUnit (T : Matrix X X ℂ) (v : Matrix X Unit ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ T) * insertRightUnit v = insertRightUnit (T * v) := by
  ext ⟨x, y⟩ z
  simp [insertRightUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

variable {N : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} {W : Matrix X Z ℂ}
  (h : SpecialDaggerFrobeniusMatrix N u 1) (iso : Wᴴ * W = 1)
  (hl : N * ((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) = W * Wᴴ * N)
  (hr : N * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) = W * Wᴴ * N)

include iso in
/-- The range projection of `W` fixes `W`. -/
theorem proj_mul_W : W * Wᴴ * W = W := by rw [Matrix.mul_assoc, iso, Matrix.mul_one]

include iso in
/-- The adjoint of `W` absorbs its range projection. -/
theorem Wadj_mul_proj : Wᴴ * (W * Wᴴ) = Wᴴ := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul]

include iso hl in
/-- The compressed product, pushed back into the algebra. -/
theorem W_mul_compress : W * (Wᴴ * N * (W ⊗ₖ W)) = N * (W ⊗ₖ W) := by
  calc W * (Wᴴ * N * (W ⊗ₖ W)) = W * Wᴴ * N * (W ⊗ₖ W) := by simp only [Matrix.mul_assoc]
    _ = N * (((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * (W ⊗ₖ W)) := by rw [← hl, Matrix.mul_assoc]
    _ = N * (W ⊗ₖ W) := by rw [← mul_kronecker_mul, proj_mul_W iso, Matrix.one_mul]

include iso hl hr in
/-- The multiplication `N` maps the product of two copies of the range of `W` into the range. -/
theorem mul_proj_kron_proj : N * ((W * Wᴴ) ⊗ₖ (W * Wᴴ)) = W * Wᴴ * N := by
  have e : (W * Wᴴ) ⊗ₖ (W * Wᴴ) =
      ((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have idem : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by rw [← Matrix.mul_assoc, proj_mul_W iso]
  calc N * ((W * Wᴴ) ⊗ₖ (W * Wᴴ))
      = N * ((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) := by
        rw [e, Matrix.mul_assoc]
    _ = W * Wᴴ * (N * ((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ))) := by rw [hl, Matrix.mul_assoc]
    _ = W * Wᴴ * N := by rw [hr, ← Matrix.mul_assoc, idem]

include iso in
/-- The Kronecker square of an isometry is an isometry. -/
theorem kron_iso : (W ⊗ₖ W)ᴴ * (W ⊗ₖ W) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, iso, one_kronecker_one]

include iso hl hr in
/-- The compressed product followed by the adjoint coordinates of its input. -/
theorem compress_mul_adj : Wᴴ * N * (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ = Wᴴ * N := by
  rw [Matrix.mul_assoc, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_assoc Wᴴ N,
    mul_proj_kron_proj iso hl hr, ← Matrix.mul_assoc, Wadj_mul_proj iso]

include iso in
/-- The compressed multiplication tensored with the identity, as a compression. -/
theorem compress_kron_one :
    (Wᴴ * N * (W ⊗ₖ W)) ⊗ₖ (1 : Matrix Z Z ℂ) =
      (W ⊗ₖ W)ᴴ * ((N ⊗ₖ (1 : Matrix X X ℂ)) * ((W ⊗ₖ W) ⊗ₖ W)) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, iso]
  simp only [Matrix.mul_assoc]

include iso in
/-- The identity tensored with the compressed multiplication, as a compression. -/
theorem one_kron_compress :
    (1 : Matrix Z Z ℂ) ⊗ₖ (Wᴴ * N * (W ⊗ₖ W)) =
      (W ⊗ₖ W)ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ N) * (W ⊗ₖ (W ⊗ₖ W))) := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, iso]
  simp only [Matrix.mul_assoc]

include iso hl hr in
/-- The projections on three factors pass the adjoint of the product on the last two. -/
theorem proj3_one_kron_adj :
    (W ⊗ₖ (W ⊗ₖ W)) * (W ⊗ₖ (W ⊗ₖ W))ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ * (W ⊗ₖ W) =
      ((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ * (W ⊗ₖ W) := by
  have ppa : ((W * Wᴴ) ⊗ₖ (W * Wᴴ)) * Nᴴ = Nᴴ * (W * Wᴴ) := by
    have e := congrArg conjTranspose (mul_proj_kron_proj iso hl hr)
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose,
      Matrix.mul_assoc] using e
  have pw : W * Wᴴ * W = W := proj_mul_W iso
  have l1 : (W ⊗ₖ (W ⊗ₖ W)) * (W ⊗ₖ (W ⊗ₖ W))ᴴ = (W * Wᴴ) ⊗ₖ ((W * Wᴴ) ⊗ₖ (W * Wᴴ)) := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have l2 : ((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ Nᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  rw [l1, l2, ← mul_kronecker_mul, Matrix.mul_one, ppa, ← mul_kronecker_mul, ← mul_kronecker_mul, pw,
    Matrix.one_mul, Matrix.mul_assoc, pw]

include h iso hl hr in
/-- **The corner of a special dagger Frobenius algebra at a projection passing its product.** -/
theorem compress_specialDaggerFrobenius :
    SpecialDaggerFrobeniusMatrix (Wᴴ * N * (W ⊗ₖ W)) (Wᴴ * u) 1 where
  leftUnit := by
    calc Wᴴ * N * (W ⊗ₖ W) * insertLeftUnit (Wᴴ * u)
        = Wᴴ * N * ((W ⊗ₖ W) * insertLeftUnit (Wᴴ * u)) := Matrix.mul_assoc _ _ _
      _ = Wᴴ * (N * (((W * Wᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit u)) * W := by
          rw [kron_insertLeftUnit, kron_one_insertLeftUnit, Matrix.mul_assoc W Wᴴ u]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * Wᴴ * (N * insertLeftUnit u)) * W := by
          rw [← Matrix.mul_assoc N, hl]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h.leftUnit, Matrix.mul_one, Wadj_mul_proj iso, iso]
  rightUnit := by
    calc Wᴴ * N * (W ⊗ₖ W) * insertRightUnit (Wᴴ * u)
        = Wᴴ * N * ((W ⊗ₖ W) * insertRightUnit (Wᴴ * u)) := Matrix.mul_assoc _ _ _
      _ = Wᴴ * (N * (((1 : Matrix X X ℂ) ⊗ₖ (W * Wᴴ)) * insertRightUnit u)) * W := by
          rw [kron_insertRightUnit, one_kron_insertRightUnit, Matrix.mul_assoc W Wᴴ u]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (W * Wᴴ * (N * insertRightUnit u)) * W := by
          rw [← Matrix.mul_assoc N, hr]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h.rightUnit, Matrix.mul_one, Wadj_mul_proj iso, iso]
  assoc := by
    have hN := h.assoc
    rw [multiplyFirstPair_eq] at hN
    rw [multiplyFirstPair_eq]
    calc Wᴴ * N * (W ⊗ₖ W) * (((Wᴴ * N * (W ⊗ₖ W)) ⊗ₖ (1 : Matrix Z Z ℂ)) *
          (ofEquiv (Equiv.prodAssoc Z Z Z))ᴴ)
        = Wᴴ * N * (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ * ((N ⊗ₖ (1 : Matrix X X ℂ)) *
            (((W ⊗ₖ W) ⊗ₖ W) * (ofEquiv (Equiv.prodAssoc Z Z Z))ᴴ)) := by
          rw [compress_kron_one iso]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (N * ((N ⊗ₖ (1 : Matrix X X ℂ)) * (ofEquiv (Equiv.prodAssoc X X X))ᴴ)) *
            (W ⊗ₖ (W ⊗ₖ W)) := by
          rw [compress_mul_adj iso hl hr, kron_assoc_perm]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * N * (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ N) * (W ⊗ₖ (W ⊗ₖ W))) := by
          rw [hN, compress_mul_adj iso hl hr]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * N * (W ⊗ₖ W) * ((1 : Matrix Z Z ℂ) ⊗ₖ (Wᴴ * N * (W ⊗ₖ W))) := by
          rw [one_kron_compress iso]
          simp only [Matrix.mul_assoc]
  special := by
    have e2 : (W ⊗ₖ W) * (Wᴴ * N * (W ⊗ₖ W))ᴴ = (Wᴴ * N)ᴴ := by
      have e := congrArg conjTranspose (compress_mul_adj iso hl hr)
      rwa [conjTranspose_mul, conjTranspose_conjTranspose] at e
    calc Wᴴ * N * (W ⊗ₖ W) * (Wᴴ * N * (W ⊗ₖ W))ᴴ
        = Wᴴ * N * (W ⊗ₖ W) * (W ⊗ₖ W)ᴴ * ((W ⊗ₖ W) * (Wᴴ * N * (W ⊗ₖ W))ᴴ) := by
          rw [Matrix.mul_assoc (Wᴴ * N * (W ⊗ₖ W)) (W ⊗ₖ W)ᴴ, ← Matrix.mul_assoc (W ⊗ₖ W)ᴴ,
            kron_iso iso, Matrix.one_mul]
      _ = Wᴴ * (N * Nᴴ) * W := by
          rw [compress_mul_adj iso hl hr, e2, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h.special, Matrix.mul_one, iso]
  frobenius := by
    have hN := h.frobenius
    rw [multiplyFirstPair_eq] at hN
    rw [multiplyFirstPair_eq]
    have wm := W_mul_compress iso hl
    calc (Wᴴ * N * (W ⊗ₖ W))ᴴ * (Wᴴ * N * (W ⊗ₖ W))
        = (W * (Wᴴ * N * (W ⊗ₖ W)))ᴴ * (W * (Wᴴ * N * (W ⊗ₖ W))) := by
          rw [conjTranspose_mul W, Matrix.mul_assoc (Wᴴ * N * (W ⊗ₖ W))ᴴ Wᴴ, ← Matrix.mul_assoc Wᴴ W,
            iso, Matrix.one_mul]
      _ = (W ⊗ₖ W)ᴴ * (Nᴴ * N) * (W ⊗ₖ W) := by
          rw [wm, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (W ⊗ₖ W)ᴴ * (N ⊗ₖ (1 : Matrix X X ℂ)) * (ofEquiv (Equiv.prodAssoc X X X))ᴴ *
            ((W ⊗ₖ (W ⊗ₖ W)) * (W ⊗ₖ (W ⊗ₖ W))ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ * (W ⊗ₖ W)) := by
          rw [proj3_one_kron_adj iso hl hr, hN]
          simp only [Matrix.mul_assoc]
      _ = (W ⊗ₖ W)ᴴ * ((N ⊗ₖ (1 : Matrix X X ℂ)) * ((W ⊗ₖ W) ⊗ₖ W)) *
            (ofEquiv (Equiv.prodAssoc Z Z Z))ᴴ *
            ((W ⊗ₖ (W ⊗ₖ W))ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ * (W ⊗ₖ W))) := by
          have perm := kron_assoc_perm W W W
          calc (W ⊗ₖ W)ᴴ * (N ⊗ₖ (1 : Matrix X X ℂ)) * (ofEquiv (Equiv.prodAssoc X X X))ᴴ *
                ((W ⊗ₖ (W ⊗ₖ W)) * (W ⊗ₖ (W ⊗ₖ W))ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ * (W ⊗ₖ W))
              = (W ⊗ₖ W)ᴴ * (N ⊗ₖ (1 : Matrix X X ℂ)) *
                  ((ofEquiv (Equiv.prodAssoc X X X))ᴴ * (W ⊗ₖ (W ⊗ₖ W))) *
                  ((W ⊗ₖ (W ⊗ₖ W))ᴴ * (((1 : Matrix X X ℂ) ⊗ₖ N)ᴴ * (W ⊗ₖ W))) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [← perm]
                simp only [Matrix.mul_assoc]
      _ = ((Wᴴ * N * (W ⊗ₖ W)) ⊗ₖ (1 : Matrix Z Z ℂ)) * (ofEquiv (Equiv.prodAssoc Z Z Z))ᴴ *
            ((1 : Matrix Z Z ℂ) ⊗ₖ (Wᴴ * N * (W ⊗ₖ W)))ᴴ := by
          rw [compress_kron_one iso, one_kron_compress iso, conjTranspose_mul, conjTranspose_mul,
            conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]

end Compress

end SymPlGH.Evaluation.Odd.Fine
